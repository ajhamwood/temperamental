import { Common } from "./common.js";



class Matrix {
  static #verify (arr) {
    if (!arr.values().every(ar => Symbol.iterator in ar && ar.every(v => v === Number(v)))) return null;
    const lens = Map.groupBy(arr, ar => ar.length);
    if (lens.size !== 1) return null;
    const { value } = lens.keys().next();
    if (value === 0) return null;
    return value
  }

  static id (n) { return Matrix.diag(Array(n).fill(1)) }
  static diag (ar) {
    return new Matrix(Array.from({ length: ar.length },
      (_, i) => Array.from({ length: ar.length }, (_, j) => i === j ? ar[i] : 0)))
  }
  static zero (m, n) { return Matrix.fill(m, n, 0) }
  static fill (m, n, v) { return new Matrix(Array.from({ length: m }, () => Array(n).fill(v))) }
  static from (m, n, fn) {
    return new Matrix(Array.from({ length: m }, (_, i) => Array.from({ length: n }, (_, j) => fn(i, j))))
  }

  static concatRaw (marr) {
    if (!marr.every(mar => Symbol.iterator in mar && mar.every(m => Matrix.prototype.isPrototypeOf(m))) ||
      !marr.every(mar => Map.groupBy(mar, m => m.dims[0]).size === 1) ||
      !marr[0].every((_, i) => Map.groupBy(marr.map(mar => mar[i]), m => m.dims[1]).size === 1)) return null;
    const res = [], addr = [0, 0];
    for (const mar of marr) {
      for (const m of mar) {
        const arr = [...m];
        for (let i = 0; i < m.dims[0]; i++) {
          if (addr[1] === 0) res.push([]);
          for (let j = 0; j < m.dims[1]; j++)
            res[addr[0] + i][addr[1] + j] = arr[i][j];
        }
        addr[1] += m.dims[1]
      }
      addr[0] += mar[0].dims[0];
      addr[1] = 0
    }
    return res
  }
  static concat (marr) { return new Matrix(Matrix.concatRaw(marr)) }
  static partitionRaw (m, rs, cs) {
    if (m.dims[0] !== Common.sum(rs) || m.dims[1] !== Common.sum(cs)) return null;
    const res = [], addr = [0, 0];
    for (let i = 0; i < rs.length; i++) {
      res.push([]);
      for (let j = 0; j < cs.length; j++) {
        res[i].push(m.#rows.slice(addr[0], addr[0] + rs[i]).map(r => r.slice(addr[1], addr[1] + cs[j])));
        addr[1] += cs[j]
      }
      addr[0] += rs[i];
      addr[1] = 0
    }
    return res
  }
  static partition (m, rs, cs) { return Matrix.partitionRaw(m, rs, cs).map(r => r.map(p => new Matrix(p))) }

  // FBx = M, with F lower triangular and B upper triangular
  static solveRaw (F, B, M) {
    const res = Array.from({ length: M.dims[0] }, () => Array(M.dims[1]).fill(0));
    for (let k = 0; k < M.dims[1]; k++) {
      let y = Array(M.dims[0]).fill(0);
      for (let i = 0; i < M.dims[0]; i++) {
        let sum = 0;
        for (let j = 0; j < i; j++) sum += F.#rows[i][j] * y[j];
        y[i] = (M.#rows[i][k] - sum) / F.#rows[i][i]
      }
      for (let i = M.dims[0] - 1; i >= 0; i--) {
        let sum = 0;
        for (let j = i + 1; j < M.dims[0]; j++) sum += B.#rows[i][j] * res[j][k];
        res[i][k] = (y[i] - sum) / B.#rows[i][i]
      }
    }
    return new Matrix(res)
  }

  dims; #rows
  constructor (arr) {
    if (Matrix.prototype.isPrototypeOf(arr)) {
      this.#rows = [ ...arr ];
      this.dims = arr.dims;
      return this
    }
    if (Iterator.prototype.isPrototypeOf(arr)) arr = [...arr];
    const cols = Matrix.#verify(arr);
    if (cols === null) return {};
    this.#rows = [...arr.values().map(ar => [...ar])];
    this.dims = [ this.#rows.length, cols ]
  }
  *[Symbol.iterator] () { for (const row of this.#rows) yield [ ...row ] }
  get [Symbol.toStringTag] () { return "Matrix" }
  * keys () { for (const i in this.#rows) for (const j in this.#rows[0]) return [i, j] }
  * values () { yield * this[Symbol.iterator]() }
  elem (i, j) { return this.#rows[i][j] }
  // Careful...
  set (i, j, v) {
    if (i >= this.dims[0] || j >= this.dims[1]) return null;
    return this.#rows[i][j] = v
  }
  equal (m) {
    if (!Matrix.prototype.isPrototypeOf(m)) return null;
    return Common.zipCmp(this.#rows, m.#rows, Common.zipCmp)
  }
  map (fn) { return new Matrix(this.#rows.map((r, i) => r.map((v, j) => fn(v, [i, j])))) }
  agg (mapFn = x => x, aggFn = (acc, x) => acc + x, init = 0) {
    return this.#rows.reduce((a, r, i) => aggFn(a, r.reduce((b, v, j) => aggFn(b, mapFn(v, [i, j]), j), init), i), init)
  }
  zip (M, fn) {
    if (!Matrix.prototype.isPrototypeOf(M) || !Common.zipCmp(this.dims, M.dims)) return null;
    return new Matrix(Common.zipWith(this.#rows, M.#rows, (rA, rB) => Common.zipWith(rA, rB, fn)))
  }
  filterRows (fn) { return new Matrix(this.#rows.filter(fn)) }
  dedupe () { return new Matrix(Common.quotient(this.#rows, Common.zipCmp)) }
  zeroRows () { return this.#rows.flatMap((r, i) => !r.some(x => x) ? [i] : []) }

  gcd () { return this.#rows.reduce((a, r) => Common.gcd(a, r.reduce((b, v) => Common.gcd(b, v), 0)), 0) }
  trace () { return this.#rows.reduce((acc, r, i) => acc + r[i], 0) }
  frob () { return Math.sqrt(this.agg(x => x * x)) }

  add (M) {
    if (!Matrix.prototype.isPrototypeOf(M) || !Common.zipCmp(this.dims, M.dims)) return null;
    return this.zip(M, (a, b) => a + b)
  }
  innerProd (M) {
    if (!Matrix.prototype.isPrototypeOf(M) || !Common.zipCmp(this.dims, M.dims)) return null;
    return this.zip(M, (a, b) => a * b)
  }

  mult (m) {
    if (!Matrix.prototype.isPrototypeOf(m) || this.dims[1] !== m.dims[0]) return null;
    return new Matrix(this.#rows.reduce((rows, _, i) => rows.concat([ m.#rows[0].reduce((row, _, j) =>
      row.concat([ m.#rows.reduce((a, r, k) => a + this.#rows[i][k] * r[j], 0) ]), []) ]), []))
  }

  tsp () {
    return new Matrix(this.#rows[0].reduce((rows, _, i) => rows.concat([
      this.#rows.reduce((row, r) => row.concat([r[i]]), [])]), []))
  }

  inv () {
    const aug = Matrix.concatRaw([[ this, Matrix.id(this.dims[0]) ]]);
    for (let i = 0; i < this.dims[0]; i++) {
      let maxi = i;
      for (let k = i; k < this.dims[0]; k++)
        if (Math.abs(aug[k][i]) > Math.abs(aug[maxi][i])) maxi = k;
      if (i !== maxi) [ aug[i], aug[maxi] ] = [ aug[maxi], aug[i] ];
      const piv = aug[i][i];
      if (Math.abs(piv) < 1e-15) return null;
      for (let j = 0; j < 2 * this.dims[0]; j++) aug[i][j] /= piv;
      for (let k = 0; k < this.dims[0]; k++)
        if (i !== k) {
          const v = aug[k][i];
          for (let j = 0; j < 2 * this.dims[0]; j++) aug[k][j] -= v * aug[i][j]
        }
    }
    return new Matrix(aug.map(r => r.slice(this.dims[0])))
  }
  invSPD () {
    const L = this.cholesky();
    return L === null ? null : Matrix.solveRaw(L, L.tsp(), Matrix.id(this.dims[0])).tsp()
  }

  // Matrix must be invertible, have no nonpositive real eigenvalues
  sqrt () {
    if (this.dims[0] !== this.dims[1]) return null;
    let Y = new Matrix(this), Z = Matrix.id(this.dims[0]);
    for (let i = 0; i < 50; i++) {
      const invY = Y.inv(), invZ = Z.inv();
      if (invY === null || invZ === null) return null;
      const
        nextY = Y.zip(invZ, (a, b) => (a + b) / 2), nextZ = Z.zip(invY, (a, b) => (a + b) / 2),
        diff = Math.sqrt(nextY.agg((x, [i, j]) => (x - Y.#rows[i][j]) ** 2));
      Y = nextY;
      Z = nextZ;
      if (!diff) break
    }
    return Y
  }

  cholesky () {
    const e = Number.EPSILON ** (2/3);
    const L = Matrix.zero(this.dims[0], this.dims[0]);
    for (let i = 0; i < this.dims[0]; i++)
      for (let j = 0; j <= i; j++) {
        if (i !== j && Math.abs(this.#rows[i][j] - this.#rows[j][i]) > e) return null;
        let sum = 0;
        for (let k = 0; k < j; k++) sum += L.#rows[i][k] * L.#rows[j][k];
        if (i === j) {
          const v = this.#rows[i][i] - sum;
          if (v <= 0) return null;
          L.#rows[i][j] = Math.sqrt(v)
        } else L.#rows[i][j] = (this.#rows[i][j] - sum) / L.#rows[j][j]
    }
    return L
  }

  ludecomp () {
    let A = this.#rows.map(row => row.slice());
    const
      U = Matrix.zero(...this.dims),
      L = Matrix.id(this.dims[0]);
    for (let i = 0; i < this.dims[0]; i++) {
      const n = this.dims[0] - i - 1, u00 = U.#rows[i][i] = A[0][0], u1T = [];
      if (u00 === 0) return {};
      for (let j = 0; j < n; j++)
        u1T[j] = U.#rows[i][j + i + 1] = A[0][j + 1];
      const l1 = [];
      for (let j = 0; j < n; j++)
        l1[j] = L.#rows[j + i + 1][i] = A[j + 1][0] / u00;
      const lu = Array(n).fill(0);
      for (let j = 0; j < n; j++) {
        lu[j] = Array(n).fill(0);
        for (let k = 0; k < n; k++)
          lu[j][k] = A[j + 1][k + 1] - l1[j] * u1T[k]
      }
      A = lu
    }
    return { L, U }
  }

  // Solving for x in this * x = M
  solve (m) {
    if (!Matrix.prototype.isPrototypeOf(m)) return null;
    if (this.dims[0] !== this.dims[1] || this.dims[1] !== m.dims[0]) return null;
    const { L, U } = this.ludecomp();
    if (L == null) return null;
    return Matrix.solveRaw(m, L, U)
  }

  // Row echelon form + independent row set
  ref () {
    const M = [ ...this ], X = Array.from({ length: this.dims[0] }, (_, i) => i), pivots = [];
    let lead = 0;
    int: for (let r = 0; r < this.dims[0]; r++) {
      if (lead >= this.dims[1]) break;
      let i = r;
      while (Math.abs(M[i][lead]) < 1e-10) {
        i++;
        if (i === this.dims[0]) {
          i = r;
          lead++;
          if (lead === this.dims[1]) break int
        }
      }
      if (i !== r) {
        [M[i], M[r]] = [M[r], M[i]];
        [X[i], X[r]] = [X[r], X[i]];
      }
      let gr;
      for (let j = 0; j < this.dims[1]; j++) gr = Common.gcd(gr, M[r][j]);
      if (gr !== 1) for (let j = 0; j < this.dims[1]; j++) M[r][j] /= gr;
      if (M[r][lead] !== 0) for (let k = r + 1; k < this.dims[0]; k++) {
        const x = M[k][lead], y = M[r][lead], g = Common.gcd(x, y);
        for (let j = 0; j < this.dims[1]; j++)
          M[k][j] = (y * M[k][j] - x * M[r][j]) / g;
      }
      pivots.push(lead++)
    }
    return { result: new Matrix(M), inds: X.filter((_, i) => M[i].some(v => v)), pivots }
  }

  rref () {
    const M = [ ...this ], X = Array.from({ length: this.dims[0] }, (_, i) => i), pivots = [];
    let lead = 0, lcm;
    int: for (let r = 0; r < this.dims[0]; r++) {
      if (lead >= this.dims[1]) break;
      let i = r;
      while (Math.abs(M[i][lead]) < 1e-10) {
        i++;
        if (i === this.dims[0]) {
          i = r;
          lead++;
          if (lead === this.dims[1]) break int
        }
      }
      if (i !== r) {
        [M[i], M[r]] = [M[r], M[i]];
        [X[i], X[r]] = [X[r], X[i]];
      }
      let gr;
      for (let j = 0; j < this.dims[1]; j++) if (M[r][j]) gr = Common.gcd(gr, Math.abs(M[r][j]));
      if (gr && gr !== 1) for (let j = 0; j < this.dims[1]; j++) M[r][j] /= gr;
      if (M[r][lead] !== 0) for (let k = 0; k < this.dims[0]; k++) {
        if (k === r) continue;
        const x = M[k][lead], y = M[r][lead], g = Common.gcd(x, y);
        let gr;
        for (let j = 0; j < this.dims[1]; j++) {
          const v = M[k][j] = (y * M[k][j] - x * M[r][j]) / g;
          if (v) gr = Common.gcd(gr, Math.abs(v));
        }
        if (gr && gr !== 1) for (let j = 0; j < this.dims[1]; j++) M[k][j] /= gr
      }
      pivots.push(lead++)
    }
    for (let i = 0; i < this.dims[0]; i++) {
      const lead = M[i].findIndex(x => x), v = M[i][lead];
      if (~lead && v !== 1) {
        lcm = v * (lcm ?? v) / Common.gcd(v, lcm);
        for (let j = lead; j < this.dims[1]; j++) M[i][j] /= v
      }
    }
    lcm ??= 1;
    return { result: new Matrix(M), inds: X.filter((_, i) => M[i].some(v => v)), pivots, lcm }
  }

  kernel () {
    const { result: M, pivots, lcm } = this.rref(), ker = [];
    for (let i = 0; i < this.dims[1]; i++) {
      if (pivots.includes(i)) continue;
      const vec = Array(this.dims[1]).fill(0);
      vec[i] = 1;
      for (let j = 0; j < this.dims[0]; j++) vec[pivots[j]] = -M.elem(j, i);
      ker.push(vec)
    }
    return ker.length ? { result: new Matrix(ker).tsp(), factor: lcm } : {}
  }

  #gramSchmidt () {
    const n = this.dims[0], B = Matrix.zero(...this.dims), M = Matrix.zero(n, n);
    for (let i = 0; i < n; i++) {
      B.#rows[i] = this.#rows[i].slice();
      for (let j = 0; j < i; j++) {
        M.#rows[i][j] = Common.dot(this.#rows[i], B.#rows[j]) / Common.dot(B.#rows[j], B.#rows[j]);
        for (let k = 0; k < this.dims[1]; k++) B.#rows[i][k] -= M.#rows[i][j] * B.#rows[j][k]
      }
    }
    return { B, M }
  }

  lattice_reduction (delta = .75) {
    if (!Common.between(.25, 1, delta)) return null;
    const n = this.dims[0], result = new Matrix(this), inv = Matrix.id(n);
    let { B, M } = this.#gramSchmidt(), k = 1;
    while (k < n) {
      for (let j = k - 1; j >= 0; j--) {
        const Mkj = M.#rows[k][j];
        if (Math.abs(Mkj) > .5) {
          const q = Math.round(Mkj);
          for (let i = 0; i < this.dims[1]; i++) result.#rows[k][i] -= q * result.#rows[j][i];
          for (let i = 0; i < n; i++) inv.#rows[k][i] -= q * inv.#rows[j][i];
          ({ B, M } = result.#gramSchmidt())
        }
      }
      const
        normK = Common.dot(B.#rows[k], B.#rows[k]),
        normK1 = Common.dot(B.#rows[k - 1], B.#rows[k - 1]),
        lovasz = normK + M.#rows[k][k - 1] ** 2 * normK1;
      if (lovasz >= delta * normK1) k += 1;
      else {
        [result.#rows[k], result.#rows[k - 1]] = [result.#rows[k - 1], result.#rows[k]];
        [inv.#rows[k], inv.#rows[k - 1]] = [inv.#rows[k - 1], inv.#rows[k]];
        ({ B, M } = result.#gramSchmidt());
        k = Math.max(k - 1, 1)
      }
    }
    return { result, inv }
  }

  hnf () {
    const H = [ ...this ], U = [ ...Matrix.id(this.dims[0]) ];
    let piv = 0;
    for (let j = 0; j < this.dims[1] && piv < this.dims[0]; j++) {
      let i = piv;
      while (H[i][j] === 0) i++;
      if (i === this.dims[0]) continue;
      if (i !== piv) {
        [H[i], H[piv]] = [H[piv], H[i]];
        [U[i], U[piv]] = [U[piv], U[i]];
      }
      for (let r = piv + 1; r < this.dims[0]; r++) {
        if (H[r][j] === 0) continue;
        const
          a = H[piv][j], b = H[r][j],
          { gcd: g, solution: [ x, y ] } = Common.gcdExt(a, b),
          u = Math.trunc(a / g), v = Math.trunc(b/ g);
        for (let c = j; c < this.dims[1]; c++) {
          const vpiv = H[piv][c], vr = H[r][c];
          H[piv][c] = x * vpiv + y * vr;
          H[r][c] = u * vr - v * vpiv
        }
        for (let c = 0; c < this.dims[0]; c++) {
          const vpiv = U[piv][c], vr = U[r][c];
          U[piv][c] = x * vpiv + y * vr;
          U[r][c] = u * vr - v * vpiv
        }
      }
      if (H[piv][j] < 0) {
        for (let c = j; c < this.dims[1]; c++) H[piv][c] = -H[piv][c];
        for (let c = 0; c < this.dims[0]; c++) U[piv][c] = -U[piv][c]
      }
      const vpiv = H[piv][j];
      for (let r = 0; r < piv; r++) {
        const q = Math.floor(H[r][j] / vpiv);
        if (q !== 0) {
          for (let c = j; c < this.dims[1]; c++) H[r][c] -= q * H[piv][c];
          for (let c = 0; c < this.dims[0]; c++) U[r][c] -= q * U[piv][c]
        }
      }
      piv++
    }
    return { result: new Matrix(H), inv: new Matrix(U) }
  }

  ipsolver (epsilon = 0) {
    // Zero-centre minimum volume enclosing ellipsoid (MVEE) case
    const
      [d, n] = this.dims, u = Array(n).fill(1 / n), s = Array(n).fill(1), aT = this.tsp(),
      outer = [...aT].map(r => { const xi = new Matrix([r]); return xi.tsp().mult(xi) }),
      tau = .995, sigma = .15; // TODO Mehrotra
    let iter = 0, nu = 0, Vuinv;
    for (; iter < 100; iter++) {
      Vuinv = Matrix.from(d, d, (i, j) => outer.reduce((a, m, k) => a + u[k] * m.elem(i, j), 0)).invSPD();
      const
        vH = aT.mult(Vuinv).mult(this),
        g = [...vH].map((r, i) => r[i]),
        L_H = vH.map((v, [i, j]) => v * v + (i === j ? s[i] / u[i] : 0)).cholesky();
      if (!epsilon && L_H === null) {
        if (iter === 0) return null;
        else break
      }
      // KKT
      const rd = Array(n);
      let sumU = 0, gap = 0, maxRes = 0;
      for (let i = 0; i < n; i++) {
        sumU += u[i];
        gap += u[i] * s[i];
        maxRes = Math.max(maxRes, Math.abs(d - Math.abs(rd[i] = nu - g[i] - s[i])))
      }
      let rp = sumU - 1, mu = sigma * gap / n;
      if ((nu = gap) < epsilon && Math.abs(rp) < epsilon && maxRes < epsilon) break;
      // Reduction
      const
        [w1] = Matrix.solveRaw(L_H, L_H.tsp(), new Matrix(u.map((v, i) => [nu - g[i] - mu / v]))).tsp(),
        [w2] = Matrix.solveRaw(L_H, L_H.tsp(), Matrix.fill(n, 1, 1)).tsp(),
        dnu = (rp - Common.sum(w1)) / Common.sum(w2),
        du = w1.map((w, i) => -w - dnu * w2[i]),
        ds = du.map((v, i) => -s[i] + (mu - v * s[i]) / u[i]);
      // Step
      let a = 1;
      for (let i = 0; i < n; i++) {
        if (du[i] < 0) a = Math.min(a, -tau * u[i] / du[i]);
        if (ds[i] < 0) a = Math.min(a, -tau * s[i] / ds[i]);
      }
      for (let i = 0; i < n; i++) {
        u[i] += a * du[i];
        s[i] += a * ds[i]
      }
    }
    return Vuinv.map(v => v / d)
  }
}



export default Matrix