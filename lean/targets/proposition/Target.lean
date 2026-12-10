import Mathlib

-- Inner-face Apollonian stages (note.tex, Section 1). Vertices are natural numbers;
-- seed G_0: outer vertices a=0, b=1, c=2 and centre o=3, edges of K_4, inner faces
-- {a,b,o}, {b,c,o}, {a,c,o}.  The outer face {a,b,c} is never subdivided.
-- `subdivide w F` inserts the new vertex w+i into the i-th inner face (x,y,z) of F,
-- joins it to x, y, z and replaces the face by its three children.
def subdivide : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)
  | _, [] => ([], [])
  | w, (x, y, z) :: rest =>
    let p := subdivide (w + 1) rest
    ((x, y, w) :: (y, z, w) :: (x, z, w) :: p.1, (w, x) :: (w, y) :: (w, z) :: p.2)

-- stage m = (N_m, inner faces of G_m, edge list of G_m); vertices of G_m are 0..N_m-1,
-- and the vertices of G_k (k ≤ m) are exactly 0..N_k-1.
def stage : ℕ → ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => (4, [(0, 1, 3), (1, 2, 3), (0, 2, 3)], [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
  | m + 1 =>
    let s := stage m
    let p := subdivide s.1 s.2.1
    (s.1 + s.2.1.length, p.1, s.2.2 ++ p.2)

-- N_m = |V(G_m)|
def numV (m : ℕ) : ℕ := (stage m).1

-- adjacency of u and v in G_m
abbrev adjRel (m u v : ℕ) : Prop := (u, v) ∈ (stage m).2.2 ∨ (v, u) ∈ (stage m).2.2

-- vertex v is a corner of the triangular face f
abbrev inFace (v : ℕ) (f : ℕ × ℕ × ℕ) : Prop := f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v

-- B_{m,k}: old-to-late adjacency, rows H = V(G_k) = {0..N_k-1},
-- columns L = V(G_m) \ V(G_k), column j being the vertex N_k + j (eq. (split)).
noncomputable def oldLate (m k : ℕ) : Matrix (Fin (numV k)) (Fin (numV m - numV k)) ℝ :=
  fun i j => if adjRel m i (numV k + j) then 1 else 0

-- Q_{m,k} = 2^{-m} B_{m,k} B_{m,k}^T
noncomputable def gramQ (m k : ℕ) : Matrix (Fin (numV k)) (Fin (numV k)) ℝ :=
  ((2 : ℝ) ^ m)⁻¹ • (oldLate m k * (oldLate m k).transpose)

-- f_k(v): number of inner faces of G_k incident with v
def faceCount (k v : ℕ) : ℕ := (stage k).2.1.countP (fun f => decide (inFace v f))

-- D_k = diag(2^{-k} f_k(v) : v ∈ H)
noncomputable def diagD (k : ℕ) : Matrix (Fin (numV k)) (Fin (numV k)) ℝ :=
  Matrix.diagonal (fun v => ((2 : ℝ) ^ k)⁻¹ * (faceCount k v : ℝ))

-- F_k: zero diagonal; F_k(u,v), u ≠ v, is the number of inner faces of G_k containing u and v
noncomputable def pairF (k : ℕ) : Matrix (Fin (numV k)) (Fin (numV k)) ℝ :=
  fun u v => if u = v then 0 else
    (((stage k).2.1.countP (fun f => decide (inFace u f ∧ inFace v f)) : ℕ) : ℝ)

-- Euclidean operator norm of a real matrix
noncomputable def opNorm {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

-- Lemma 4 (lem:gram), with t = m - k (k < m, so no truncation)
def wishpool_target_prop : Prop :=
  ∀ m k : ℕ, k < m →
    gramQ m k = (1 - ((2 : ℝ) ^ (m - k))⁻¹) • diagD k
                  + (((m - k : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹) • pairF k ∧
    opNorm (gramQ m k - diagD k) ≤ 3 * (1 + 2 * ((m - k : ℕ) : ℝ)) * ((2 : ℝ) ^ (m - k))⁻¹
