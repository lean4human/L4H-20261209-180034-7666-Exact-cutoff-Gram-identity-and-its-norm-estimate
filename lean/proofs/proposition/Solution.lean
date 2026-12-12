import Target

abbrev ApFaces := List (ℕ × ℕ × ℕ)

def apValid (n : ℕ) (F : ApFaces) : Prop :=
  ∀ f ∈ F, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < n

lemma ap_tail {n : ℕ} {f} {F : ApFaces} (h : apValid n (f :: F)) :
    apValid n F :=
  fun g hg => h g (List.mem_cons_of_mem _ hg)

lemma ap_sub_bounds {n w : ℕ} {F : ApFaces} (h : apValid n F) (hw : n ≤ w) :
    apValid (w + F.length) (subdivide w F).1 ∧
    ∀ e ∈ (subdivide w F).2, w ≤ e.1 ∧ e.1 < w + F.length ∧ e.2 < n := by
  induction F generalizing w with
  | nil => simp [subdivide, apValid]
  | cons f F ih =>
    obtain ⟨x,y,z⟩ := f
    obtain ⟨hxy,hyz,hz⟩ := h (x,y,z) (by simp)
    obtain ⟨ht,he⟩ := ih (w := w+1) (ap_tail h) (by omega)
    dsimp only at hxy hyz hz
    simp only [subdivide, List.length_cons]
    constructor
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | rfl | rfl | hg
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega
      · have := ht g hg
        omega
    · intro e he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | rfl | rfl | he'
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega
      · have := he e he'
        omega

lemma ap_num (m : ℕ) :
    numV (m+1) = numV m + (stage m).2.1.length := rfl

lemma ap_mono : Monotone numV :=
  monotone_nat_of_le_succ fun m => by rw [ap_num]; omega

lemma ap_stage (m : ℕ) :
    apValid (numV m) (stage m).2.1 ∧
    ∀ e ∈ (stage m).2.2, e.1 < numV m ∧ e.2 < numV m := by
  induction m with
  | zero =>
    simp [apValid, numV, stage]
  | succ m ih =>
    obtain ⟨hf,he⟩ := ap_sub_bounds ih.1 le_rfl
    refine ⟨hf, ?_⟩
    intro e h
    change e ∈ (stage m).2.2 ++ (subdivide (numV m) (stage m).2.1).2 at h
    rw [ap_num]
    rcases List.mem_append.mp h with h | h
    · have := ih.2 e h
      omega
    · have := he e h
      omega

def apCount (F : ApFaces) (u v : ℕ) : ℕ :=
  F.countP fun f => decide (inFace u f ∧ inFace v f)

lemma ap_self (m u : ℕ) : apCount (stage m).2.1 u u = faceCount m u := by
  simp [apCount, faceCount]

lemma ap_cons (F : ApFaces) (f : ℕ × ℕ × ℕ) (u v : ℕ) :
    apCount (f :: F) u v = apCount F u v +
      if inFace u f ∧ inFace v f then 1 else 0 := by
  simp [apCount, List.countP_cons]

lemma ap_double {w u v : ℕ} {F : ApFaces} (h : apValid w F)
    (hu : u < w) (hv : v < w) :
    apCount (subdivide w F).1 u v = (if u = v then 2 else 1) * apCount F u v := by
  induction F generalizing w with
  | nil => simp [subdivide, apCount]
  | cons f F ih =>
    obtain ⟨x,y,z⟩ := f
    have hxyz := h (x,y,z) (by simp)
    dsimp at hxyz
    have ht : apValid (w+1) F := by
      intro g hg
      have := ap_tail h g hg
      omega
    simp only [subdivide, ap_cons, ih ht (by omega) (by omega), Nat.mul_add,
      inFace, ne_of_gt hu, ne_of_gt hv, or_false]
    simp only [ite_mul, Nat.one_mul, Nat.two_mul]
    grind

lemma ap_new {n w v : ℕ} {F : ApFaces} (h : apValid n F) (hv : n ≤ v) :
    apCount (subdivide w F).1 v v ≤ if v < w then 0 else 3 := by
  induction F generalizing w with
  | nil => simp [subdivide, apCount]
  | cons f F ih =>
    obtain ⟨x,y,z⟩ := f
    have hxyz := h (x,y,z) (by simp)
    dsimp at hxyz
    have ht := ih (w := w+1) (ap_tail h)
    simp only [subdivide, ap_cons, inFace, and_self]
    split_ifs at * <;> omega

lemma ap_bound (m v : ℕ) : faceCount m v ≤ 3 * 2^m := by
  induction m with
  | zero =>
    have h := List.countP_le_length (p := fun f => decide (inFace v f)) (l := (stage 0).2.1)
    exact h
  | succ m ih =>
    rw [← ap_self, pow_succ]
    change apCount (subdivide (numV m) (stage m).2.1).1 v v ≤ _
    by_cases hv : v < numV m
    · rw [ap_double (ap_stage m).1 hv hv, ite_eq_left rfl, ap_self]
      omega
    · have h := ap_new (w := numV m) (ap_stage m).1 (le_of_not_gt hv)
      rw [ite_eq_right hv] at h
      have hp : 0 < 2^m := by positivity
      omega

lemma ap_edge (w u : ℕ) (F : ApFaces) (i : ℕ) (hi : i < F.length) :
    (w+i,u) ∈ (subdivide w F).2 ↔ inFace u F[i] := by
  induction F generalizing w i with
  | nil => simp at hi
  | cons f F ih =>
    obtain ⟨x,y,z⟩ := f
    cases i with
    | zero =>
      have aux (a : ℕ) (L : ApFaces) (ha : w < a) : (w,u) ∉ (subdivide a L).2 := by
        induction L generalizing a with
        | nil => simp [subdivide]
        | cons g L ht =>
          obtain ⟨b,c,d⟩ := g
          simp [subdivide, ne_of_lt ha, ht (a+1) (by omega)]
      simp [subdivide, aux (w+1) F (by omega), inFace, eq_comm]
    | succ i =>
      have hi' : i < F.length := by simpa using hi
      have hn : w+1+i ≠ w := by omega
      rw [show w+i.succ = w+1+i by omega]
      simp [subdivide, hn, ih (w+1) i hi']

lemma ap_old (m u v : ℕ) (hu : u < numV m) (hv : v < numV m) :
    adjRel (m+1) u v ↔ adjRel m u v := by
  have he := (ap_sub_bounds (ap_stage m).1 le_rfl).2
  have hn : (u,v) ∉ (subdivide (numV m) (stage m).2.1).2 :=
    fun h => (Nat.not_le.mpr hu) (he _ h).1
  have hn' : (v,u) ∉ (subdivide (numV m) (stage m).2.1).2 :=
    fun h => (Nat.not_le.mpr hv) (he _ h).1
  simp only [adjRel, stage, List.mem_append, ← show numV m = (stage m).1 from rfl,
    hn, hn', or_false]

lemma ap_born (m u : ℕ) (hu : u < numV m) (i : ℕ) (hi : i < (stage m).2.1.length) :
    adjRel (m+1) u (numV m+i) ↔ inFace u (stage m).2.1[i] := by
  have he := (ap_stage m).2
  have h1 : (u,numV m+i) ∉ (stage m).2.2 := by
    intro h
    have := (he _ h).2
    dsimp at this
    omega
  have h2 : (numV m+i,u) ∉ (stage m).2.2 := by
    intro h
    have := (he _ h).1
    dsimp at this
    omega
  have hn : (u,numV m+i) ∉ (subdivide (numV m) (stage m).2.1).2 :=
    fun h => (Nat.not_le.mpr hu) ((ap_sub_bounds (ap_stage m).1 le_rfl).2 _ h).1
  simp only [adjRel, stage, List.mem_append, ← show numV m = (stage m).1 from rfl,
    h1, h2, hn, false_or, ap_edge _ _ _ _ hi]

lemma ap_sum_faces (F : ApFaces) (u v : ℕ) (g : ℕ → ℝ)
    (h : ∀ i (hi : i < F.length), g i =
      if inFace u F[i] ∧ inFace v F[i] then 1 else 0) :
    ∑ i ∈ Finset.range F.length, g i = (apCount F u v : ℝ) := by
  induction F generalizing g with
  | nil => simp [apCount]
  | cons f F ih =>
    rw [List.length_cons, Finset.sum_range_succ', h 0 (by simp), ap_cons]
    have h' := ih (fun i => g (i+1)) (fun i hi => by
      exact h (i+1) (by simpa using hi))
    simp only [h', List.getElem_cons_zero, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]

noncomputable def apCommon (m k u v : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (numV m - numV k),
    if adjRel m u (numV k+j) ∧ adjRel m v (numV k+j) then (1 : ℝ) else 0

lemma ap_step (m k u v : ℕ) (hk : k ≤ m) (hu : u < numV k) (hv : v < numV k) :
    apCommon (m+1) k u v = apCommon m k u v + apCount (stage m).2.1 u v := by
  have hn := ap_mono hk
  have hu' := hu.trans_le hn
  have hv' := hv.trans_le hn
  unfold apCommon
  rw [ap_num, show numV m + (stage m).2.1.length - numV k =
    numV m - numV k + (stage m).2.1.length by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp only [ap_old _ _ _ hu' (by omega : numV k+j < numV m),
      ap_old _ _ _ hv' (by omega : numV k+j < numV m)]
  · apply ap_sum_faces
    intro i hi
    rw [show numV k + (numV m - numV k + i) = numV m+i by omega]
    simp only [ap_born m u hu' i hi, ap_born m v hv' i hi]

lemma ap_counts (k t u v : ℕ) (hu : u < numV k) (hv : v < numV k) :
    (apCount (stage (k+t)).2.1 u v : ℝ) =
      (if u = v then (2 : ℝ)^t else 1) * apCount (stage k).2.1 u v ∧
    apCommon (k+t) k u v =
      (if u = v then (2 : ℝ)^t - 1 else (t : ℝ)) * apCount (stage k).2.1 u v := by
  induction t with
  | zero => simp [apCommon]
  | succ t ih =>
    have hn := ap_mono (Nat.le_add_right k t)
    have h := ap_double (ap_stage (k+t)).1 (hu.trans_le hn) (hv.trans_le hn)
    change apCount (stage (k+t+1)).2.1 u v = _ at h
    rw [Nat.add_succ, ap_step _ _ _ _ (by omega) hu hv, h, Nat.cast_mul, ih.1, ih.2]
    by_cases he : u = v <;> simp only [he, ite_true, ite_false, Nat.cast_ofNat,
      Nat.cast_succ, pow_succ] <;> constructor <;> ring

lemma ap_gram_entry (m k : ℕ) (u v : Fin (numV k)) :
    gramQ m k u v = ((2 : ℝ)^m)⁻¹ * apCommon m k u v := by
  rw [gramQ, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, apCommon,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_apply, oldLate]
  split_ifs <;> simp_all

lemma ap_identity (m k : ℕ) (hk : k ≤ m) :
    gramQ m k = (1 - ((2 : ℝ) ^ (m-k))⁻¹) • diagD k +
      (((m-k : ℕ) : ℝ) * ((2 : ℝ)^m)⁻¹) • pairF k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  ext u v
  rw [ap_gram_entry, (ap_counts k t u v u.isLt v.isLt).2, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl, ap_self, diagD, Matrix.diagonal_apply_eq, pairF, ite_eq_left rfl, pow_add]
    field_simp
    ring
  · rw [ite_eq_right (show u.val ≠ v.val from fun he => h (Fin.ext he)),
      diagD, Matrix.diagonal_apply_ne _ h, pairF, ite_eq_right h]
    unfold apCount
    ring

lemma ap_row_sq {n : ℕ} (a x : Fin n → ℝ) :
    (∑ i, a i * x i)^2 ≤ (∑ i, |a i|) * ∑ i, |a i| * (x i)^2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => abs_nonneg _
  · exact fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  · intro i _
    rw [← mul_assoc, ← sq, sq_abs, mul_pow]

lemma ap_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hs : ∀ i j, A i j = A j i) (hr : ∀ i, ∑ j, |A i j| ≤ C) (x : Fin n → ℝ) :
    ∑ i, (∑ j, A i j * x j)^2 ≤ C^2 * ∑ i, (x i)^2 := by
  calc
    _ ≤ ∑ i, C * ∑ j, |A i j| * (x j)^2 := by
        refine Finset.sum_le_sum fun i _ => (ap_row_sq (A i) x).trans ?_
        exact mul_le_mul_of_nonneg_right (hr i)
          (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = C * ∑ j, (∑ i, |A i j|) * (x j)^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ C * ∑ j, C * (x j)^2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
          congrArg abs (hs i j))) (hr j)
    _ = _ := by rw [← Finset.mul_sum, sq C, mul_assoc]

lemma ap_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hs : ∀ i j, A i j = A j i) (hr : ∀ i, ∑ j, |A i j| ≤ C) :
    opNorm A ≤ C := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact ap_schur A C hc hs hr (fun j => x j)

lemma ap_three {n : ℕ} {f : ℕ × ℕ × ℕ}
    (h : f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < n) :
    ∑ i ∈ Finset.range n, (if inFace i f then (1 : ℝ) else 0) = 3 := by
  obtain ⟨x,y,z⟩ := f
  dsimp at h
  have hx : x < n := by omega
  have hy : y < n := by omega
  have hz : z < n := h.2.2
  have he (i : ℕ) : (if inFace i (x,y,z) then (1 : ℝ) else 0) =
      (if x = i then 1 else 0) + (if y = i then 1 else 0) + (if z = i then 1 else 0) := by
    simp only [inFace]
    split_ifs <;> norm_num <;> omega
  simp_rw [he, Finset.sum_add_distrib]
  norm_num [Finset.mem_range, hx, hy, hz]

lemma ap_row_all {n : ℕ} {F : ApFaces} (h : apValid n F) (u : ℕ) :
    ∑ i ∈ Finset.range n, (apCount F u i : ℝ) = 3 * apCount F u u := by
  induction F with
  | nil => simp [apCount]
  | cons f F ih =>
    have h3 := ap_three (h f (by simp))
    simp only [ap_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib, ih (ap_tail h)]
    by_cases hf : inFace u f <;> simp [hf, h3]
    ring

lemma ap_pair_row (k : ℕ) (u : Fin (numV k)) :
    ∑ v, pairF k u v = 2 * faceCount k u := by
  have he (v : Fin (numV k)) :
      pairF k u v = (apCount (stage k).2.1 u v : ℝ) -
        (if u = v then (faceCount k u : ℝ) else 0) := by
    by_cases h : u = v
    · subst v
      simp [pairF, ap_self]
    · simp [pairF, h, apCount]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun i => (apCount (stage k).2.1 u i : ℝ)),
    ap_row_all (ap_stage k).1, ap_self]
  simp
  ring

lemma ap_pair_symm (k : ℕ) (u v : Fin (numV k)) :
    pairF k u v = pairF k v u := by
  simp [pairF, eq_comm, and_comm]

lemma ap_error (m k : ℕ) (hk : k ≤ m) (u v : Fin (numV k)) :
    (gramQ m k - diagD k) u v =
    ((2 : ℝ)^m)⁻¹ * (((m-k : ℕ) : ℝ) * pairF k u v -
      if u = v then (faceCount k u : ℝ) else 0) := by
  rw [Matrix.sub_apply, ap_identity m k hk, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases he : u = v
  · subst v
    rw [ite_eq_left rfl, diagD, Matrix.diagonal_apply_eq,
      show (2 : ℝ)^m = 2^k * 2^(m-k) by rw [← pow_add, Nat.add_sub_of_le hk]]
    field_simp
    ring
  · rw [ite_eq_right he, diagD, Matrix.diagonal_apply_ne _ he]
    ring

lemma ap_abs (m k : ℕ) (hk : k ≤ m) (u v : Fin (numV k)) :
    |(gramQ m k - diagD k) u v| =
    ((2 : ℝ)^m)⁻¹ * (((m-k : ℕ) : ℝ) * pairF k u v +
      if u = v then (faceCount k u : ℝ) else 0) := by
  rw [ap_error m k hk, abs_mul, abs_of_pos (by positivity : 0 < ((2 : ℝ)^m)⁻¹)]
  by_cases he : u = v
  · subst v
    simp [pairF]
  · rw [ite_eq_right he, sub_zero, add_zero, abs_of_nonneg]
    rw [pairF, ite_eq_right he]
    positivity

lemma ap_scale (k t : ℕ) (f : ℝ) (hf : f ≤ 3 * (2 : ℝ)^k) :
    ((2 : ℝ)^(k+t))⁻¹ * (t * (2 * f) + f) ≤ 3 * (1 + 2 * t) * ((2 : ℝ)^t)⁻¹ := by
  calc
    _ ≤ ((2 : ℝ)^(k+t))⁻¹ * (t * (2 * (3 * (2 : ℝ)^k)) + 3 * (2 : ℝ)^k) := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring

theorem wishpool_solution : wishpool_target_prop := by
  intro m k hk
  refine ⟨ap_identity m k hk.le, ap_norm _ _ (by positivity) ?_ ?_⟩
  · intro u v
    rw [ap_error m k hk.le, ap_error m k hk.le, ap_pair_symm k u v]
    by_cases h : u = v
    · subst v
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · intro u
    simp_rw [ap_abs m k hk.le]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ap_pair_row, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    have h := ap_scale k (m-k) (faceCount k u) (by exact_mod_cast ap_bound k u)
    rwa [Nat.add_sub_of_le hk.le] at h
