import Target

-- Part 1: Matrix exponential helpers (intertwining, add_of_commute, orthogonality)

lemma gl_entry_bound {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∀ i j : n, |(A ^ k) i j| ≤ M ^ k := by
  let M : ℝ := 1 + ∑ i : n, ∑ j : n, |A i j|
  have hM0 : 0 ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ ∑ i : n, ∑ j : n, |A i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ ∑ i : n, ∑ j : n, |A i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  refine ⟨M, hM0, fun k => ?_⟩
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply, pow_succ']
    calc
      |∑ x : n, A i x * (A ^ k) x j|
          ≤ ∑ x : n, |A i x * (A ^ k) x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : n, |A i x| * |(A ^ k) x j| := by
            refine Finset.sum_congr rfl fun x _ => abs_mul _ _
      _ ≤ ∑ x : n, |A i x| * M ^ k := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (ih x j) (abs_nonneg _)
      _ = (∑ x : n, |A i x|) * M ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ M * M ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM0 k)
            have hle : ∑ x : n, |A i x| ≤ ∑ a : n, ∑ x : n, |A a x| :=
              Finset.single_le_sum (f := fun a : n => ∑ x : n, |A a x|)
                (fun a _ => Finset.sum_nonneg fun x _ => abs_nonneg _) (Finset.mem_univ i)
            dsimp [M]
            linarith

lemma gl_exp_entry_summable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i j : n) :
    Summable (fun k : ℕ => ‖((k.factorial : ℝ)⁻¹) * (A ^ k) i j‖) := by
  rcases gl_entry_bound A with ⟨M, hM0, hbound⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (Real.summable_pow_div_factorial M)
  intro k
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hbound k i j) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma gl_exp_summable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) := by
  refine (Pi.summable (f := fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k)).mpr fun i => ?_
  refine (Pi.summable (f := fun k : ℕ => (((k.factorial : ℝ)⁻¹) • A ^ k) i)).mpr fun j => ?_
  exact (gl_exp_entry_summable A i j).of_norm

lemma gl_exp_eq_tsum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]

lemma gl_exp_entry_eq_tsum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i j : n) :
    NormedSpace.exp A i j = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (A ^ k) i j := by
  rw [gl_exp_eq_tsum]
  have h1 := (gl_exp_summable A).hasSum
  have h2 := (Pi.hasSum.mp h1) i
  have h3 := (Pi.hasSum.mp h2) j
  exact h3.tsum_eq.symm

lemma gl_exp_transpose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (NormedSpace.exp A).transpose = NormedSpace.exp A.transpose := by
  ext i j
  rw [Matrix.transpose_apply, gl_exp_entry_eq_tsum, gl_exp_entry_eq_tsum]
  congr 1
  funext k
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

lemma gl_exp_intertwine {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (Q : Matrix α β ℝ) (h : A * Q = Q * B) :
    NormedSpace.exp A * Q = Q * NormedSpace.exp B := by
  have hpow : ∀ k : ℕ, A ^ k * Q = Q * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, gl_exp_entry_eq_tsum]
  have hL : ∀ x : α, (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (A ^ k) i x) * Q x j =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ((A ^ k) i x * Q x j) := by
    intro x
    rw [← tsum_mul_right]
    congr 1; funext k; ring
  have hR : ∀ y : β, Q i y * (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (B ^ k) y j) =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (Q i y * (B ^ k) y j) := by
    intro y
    rw [← tsum_mul_left]
    congr 1; funext k; ring
  simp_rw [hL, hR]
  have hsL : ∀ x : α, Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ((A ^ k) i x * Q x j)) := by
    intro x
    have h1 := ((gl_exp_entry_summable A i x).of_norm).mul_right (Q x j)
    refine h1.congr fun k => by ring
  have hsR : ∀ y : β, Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (Q i y * (B ^ k) y j)) := by
    intro y
    have h1 := ((gl_exp_entry_summable B y j).of_norm).mul_left (Q i y)
    refine h1.congr fun k => by ring
  rw [← Summable.tsum_finsetSum (fun x _ => hsL x), ← Summable.tsum_finsetSum (fun y _ => hsR y)]
  congr 1; funext k
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact congr_fun (congr_fun (hpow k) i) j

lemma gl_exp_add_comm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (h : A * B = B * A) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  ext i j
  rw [gl_exp_entry_eq_tsum, Matrix.mul_apply]
  have hterm : ∀ x : n,
      NormedSpace.exp A i x * NormedSpace.exp B x j =
        ∑' m : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((p.1.factorial : ℝ)⁻¹) * (A ^ p.1) i x) *
          (((p.2.factorial : ℝ)⁻¹) * (B ^ p.2) x j) := by
    intro x
    rw [gl_exp_entry_eq_tsum, gl_exp_entry_eq_tsum]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (gl_exp_entry_summable A i x) (gl_exp_entry_summable B x j)
  simp_rw [hterm]
  have hsum_x : ∀ x : n, Summable (fun m : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (((p.1.factorial : ℝ)⁻¹) * (A ^ p.1) i x) *
      (((p.2.factorial : ℝ)⁻¹) * (B ^ p.2) x j)) := fun x =>
    (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (gl_exp_entry_summable A i x) (gl_exp_entry_summable B x j)).of_norm
  rw [← Summable.tsum_finsetSum (fun x _ => hsum_x x)]
  congr 1
  funext m
  have hbinom : (A + B) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) • (A ^ k * B ^ (m - k)) := by
    have hc : Commute A B := h
    rw [hc.add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext a b
    simp [Matrix.mul_apply, Matrix.natCast_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [hbinom, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    ∑ x : n, (((a.factorial : ℝ)⁻¹) * (A ^ a) i x) * (((b.factorial : ℝ)⁻¹) * (B ^ b) x j))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (m.factorial : ℝ)⁻¹ * (m.choose k : ℝ) =
      ((k.factorial : ℝ)⁻¹) * (((m - k).factorial : ℝ)⁻¹) := by
    have hnat : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk0 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    field_simp
    linarith
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rw [← mul_assoc, hchoose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma gl_exp_skew_orth {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.transpose = -A) :
    (NormedSpace.exp A).transpose * NormedSpace.exp A = 1 := by
  rw [gl_exp_transpose, hA]
  have hcomm : (-A) * A = A * (-A) := by simp
  rw [← gl_exp_add_comm (-A) A hcomm, neg_add_cancel, NormedSpace.exp_zero]

lemma gl_exp_col_eq_basis {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.transpose = -A) (j h : n)
    (h1 : NormedSpace.exp A h j = 1) :
    ∀ x : n, NormedSpace.exp A x j = if x = h then 1 else 0 := by
  have horth := gl_exp_skew_orth A hA
  have hjj : ((NormedSpace.exp A).transpose * NormedSpace.exp A) j j = 1 := by
    rw [horth]; simp
  have hsum : ∑ x : n, (NormedSpace.exp A x j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hjj
  have hrest : ∑ x ∈ Finset.univ.erase h, (NormedSpace.exp A x j) ^ 2 = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun x : n => (NormedSpace.exp A x j) ^ 2)
      (Finset.mem_univ h)
    rw [h1, one_pow] at hsplit
    linarith
  intro x
  by_cases hxh : x = h
  · subst hxh; simpa using h1
  · simp only [hxh, ↓reduceIte]
    have hmem : x ∈ Finset.univ.erase h := Finset.mem_erase.mpr ⟨hxh, Finset.mem_univ x⟩
    have hsq : (NormedSpace.exp A x j) ^ 2 = 0 := by
      have hle : (NormedSpace.exp A x j) ^ 2 ≤
          ∑ y ∈ Finset.univ.erase h, (NormedSpace.exp A y j) ^ 2 :=
        Finset.single_le_sum (f := fun y : n => (NormedSpace.exp A y j) ^ 2)
          (fun y _ => sq_nonneg _) hmem
      have hge : 0 ≤ (NormedSpace.exp A x j) ^ 2 := sq_nonneg _
      linarith
    exact sq_eq_zero_iff.mp hsq

-- Part 2: Irrational angle alpha = arccos(-3/5) and mod-5 non-vanishing of sin(m * alpha)

noncomputable def gl_alpha : ℝ := Real.arccos (-3 / 5)

lemma gl_cos_alpha : Real.cos gl_alpha = -3 / 5 := by
  unfold gl_alpha
  exact Real.cos_arccos (by norm_num) (by norm_num)

lemma gl_sin_alpha : Real.sin gl_alpha = 4 / 5 := by
  have hnonneg : 0 ≤ Real.sin gl_alpha := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsq : (Real.sin gl_alpha) ^ 2 = (4 / 5 : ℝ) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq gl_alpha
    rw [gl_cos_alpha] at h1
    linarith
  nlinarith

def gl_pair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 =>
    let p := gl_pair m
    (-3 * p.1 - 4 * p.2, 4 * p.1 - 3 * p.2)

lemma gl_pair_trig (m : ℕ) :
    (5 : ℝ) ^ m * Real.cos (m * gl_alpha) = (gl_pair m).1 ∧
    (5 : ℝ) ^ m * Real.sin (m * gl_alpha) = (gl_pair m).2 := by
  induction m with
  | zero => simp [gl_pair]
  | succ m ih =>
    rcases ih with ⟨hc, hs⟩
    have hcast : ((m + 1 : ℕ) : ℝ) * gl_alpha = (m : ℝ) * gl_alpha + gl_alpha := by
      push_cast; ring
    rw [hcast, Real.cos_add, Real.sin_add, gl_cos_alpha, gl_sin_alpha]
    simp only [gl_pair]
    push_cast
    constructor
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; nlinarith

lemma gl_pair_mod5 (m : ℕ) (hm : 0 < m) :
    ((gl_pair m).1 % 5 = 2 ∧ (gl_pair m).2 % 5 = 4) ∨
    ((gl_pair m).1 % 5 = 3 ∧ (gl_pair m).2 % 5 = 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  clear hm
  induction k with
  | zero => left; decide
  | succ k ih =>
    let a := (gl_pair k.succ).1
    let b := (gl_pair k.succ).2
    change ((-3 * a - 4 * b) % 5 = 2 ∧ (4 * a - 3 * b) % 5 = 4) ∨
           ((-3 * a - 4 * b) % 5 = 3 ∧ (4 * a - 3 * b) % 5 = 1)
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; constructor <;> omega
    · left; constructor <;> omega

lemma gl_sin_nat_mul_alpha_ne_zero (m : ℕ) (hm : 0 < m) :
    Real.sin ((m : ℝ) * gl_alpha) ≠ 0 := by
  intro hzero
  have h2 := (gl_pair_trig m).2
  rw [hzero, mul_zero] at h2
  have hz : (gl_pair m).2 = 0 := by exact_mod_cast h2.symm
  rcases gl_pair_mod5 m hm with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

-- Part 3: The 9x9 skew-symmetric matrix A0 and its explicit exponential

def gl_A0 : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match i.1 with
    | 3 => if j.1 = 4 then -1 else 0
    | 4 => if j.1 = 3 then 1 else 0
    | 5 => if j.1 = 6 then -1 else 0
    | 6 => if j.1 = 5 then 1 else 0
    | 7 => if j.1 = 8 then -2 else 0
    | 8 => if j.1 = 7 then 2 else 0
    | _ => 0

noncomputable def gl_expA0 (t : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match i.1 with
    | 0 => if j.1 = 0 then 1 else 0
    | 1 => if j.1 = 1 then 1 else 0
    | 2 => if j.1 = 2 then 1 else 0
    | 3 => if j.1 = 3 then Real.cos t else if j.1 = 4 then -Real.sin t else 0
    | 4 => if j.1 = 3 then Real.sin t else if j.1 = 4 then Real.cos t else 0
    | 5 => if j.1 = 5 then Real.cos t else if j.1 = 6 then -Real.sin t else 0
    | 6 => if j.1 = 5 then Real.sin t else if j.1 = 6 then Real.cos t else 0
    | 7 => if j.1 = 7 then Real.cos (2 * t) else if j.1 = 8 then -Real.sin (2 * t) else 0
    | 8 => if j.1 = 7 then Real.sin (2 * t) else if j.1 = 8 then Real.cos (2 * t) else 0
    | _ => 0

lemma gl_fin9_elim {P : Fin 9 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩)
    (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩) (h8 : P ⟨8, by omega⟩) :
    ∀ i : Fin 9, P i := by
  rintro ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · omega

lemma gl_fin3_elim {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) :
    ∀ i : Fin 3, P i := by
  rintro ⟨i, hi⟩
  rcases i with _ | _ | _ | _
  · exact h0
  · exact h1
  · exact h2
  · omega

lemma gl_A0_entry_skew {R : Type*} [Ring R] (a b : ℕ) :
    (match b with
      | 3 => if a = 4 then (-1 : R) else 0
      | 4 => if a = 3 then 1 else 0
      | 5 => if a = 6 then -1 else 0
      | 6 => if a = 5 then 1 else 0
      | 7 => if a = 8 then -2 else 0
      | 8 => if a = 7 then 2 else 0
      | _ => 0) =
    -(match a with
      | 3 => if b = 4 then (-1 : R) else 0
      | 4 => if b = 3 then 1 else 0
      | 5 => if b = 6 then -1 else 0
      | 6 => if b = 5 then 1 else 0
      | 7 => if b = 8 then -2 else 0
      | 8 => if b = 7 then 2 else 0
      | _ => 0) := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | a <;>
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;>
    first | exact neg_zero.symm | exact (neg_neg _).symm | rfl

lemma gl_A0_transpose : gl_A0.transpose = -gl_A0 := by
  ext p q
  exact gl_A0_entry_skew p.1 q.1

lemma gl_sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ k : Fin 9, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ +
      f ⟨6, by omega⟩ + f ⟨7, by omega⟩ + f ⟨8, by omega⟩ := by
  simp [Fin.sum_univ_succ, add_assoc]

def gl_cosTerm (r : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * r ^ k else 0

def gl_sinTerm (r : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) * r ^ k else 0

lemma gl_cosTerm_succ (r : ℝ) (k : ℕ) :
    gl_cosTerm r (k + 1) = -r * gl_sinTerm r k := by
  unfold gl_cosTerm gl_sinTerm
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    have h2 : k % 2 ≠ 1 := by omega
    simp [h1, h2]
  · have h1 : (k + 1) % 2 = 0 := by omega
    have h2 : k % 2 = 1 := by omega
    have h3 : (k + 1) / 2 = k / 2 + 1 := by omega
    simp only [h1, h2, ↓reduceIte, h3, pow_succ]
    ring

lemma gl_sinTerm_succ (r : ℝ) (k : ℕ) :
    gl_sinTerm r (k + 1) = r * gl_cosTerm r k := by
  unfold gl_cosTerm gl_sinTerm
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    have h2 : (k + 1) / 2 = k / 2 := by omega
    simp only [h1, h, ↓reduceIte, h2, pow_succ]
    ring
  · have h1 : (k + 1) % 2 ≠ 1 := by omega
    simp [h1, h]

def gl_powA0 (t : ℝ) (k : ℕ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match i.1 with
    | 0 => if j.1 = 0 ∧ k = 0 then 1 else 0
    | 1 => if j.1 = 1 ∧ k = 0 then 1 else 0
    | 2 => if j.1 = 2 ∧ k = 0 then 1 else 0
    | 3 => if j.1 = 3 then gl_cosTerm t k else if j.1 = 4 then -gl_sinTerm t k else 0
    | 4 => if j.1 = 3 then gl_sinTerm t k else if j.1 = 4 then gl_cosTerm t k else 0
    | 5 => if j.1 = 5 then gl_cosTerm t k else if j.1 = 6 then -gl_sinTerm t k else 0
    | 6 => if j.1 = 5 then gl_sinTerm t k else if j.1 = 6 then gl_cosTerm t k else 0
    | 7 => if j.1 = 7 then gl_cosTerm (2 * t) k else if j.1 = 8 then -gl_sinTerm (2 * t) k else 0
    | 8 => if j.1 = 7 then gl_sinTerm (2 * t) k else if j.1 = 8 then gl_cosTerm (2 * t) k else 0
    | _ => 0

lemma gl_powA0_eq (t : ℝ) (k : ℕ) : (t • gl_A0) ^ k = gl_powA0 t k := by
  induction k with
  | zero =>
    ext i j
    revert i; refine gl_fin9_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [pow_zero, gl_powA0, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff,
        gl_cosTerm, gl_sinTerm, Nat.zero_mod, Nat.zero_div, mul_one, ↓reduceIte, and_true];
       split_ifs <;> first | rfl | omega | simp_all)
  | succ k ih =>
    rw [pow_succ', ih]
    ext i j
    simp only [Matrix.mul_apply, gl_sum_fin9]
    revert i; refine gl_fin9_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [gl_powA0, gl_A0, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul];
       simp only [OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte,
         Nat.succ_ne_zero, and_false, mul_zero, zero_mul, zero_add, add_zero];
       try (split_ifs <;> (try simp only [gl_cosTerm_succ, gl_sinTerm_succ]) <;> ring))

lemma gl_tsum_cos_even (r : ℝ) :
    ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * gl_cosTerm r k = Real.cos r := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
  have hzero : ∀ k : ℕ, k ∉ Set.range (fun n : ℕ => 2 * n) →
      (k.factorial : ℝ)⁻¹ * gl_cosTerm r k = 0 := by
    intro k hk
    unfold gl_cosTerm
    have hne : k % 2 ≠ 0 := by
      intro h0
      exact hk ⟨k / 2, by dsimp only; omega⟩
    simp [hne]
  have hcomp : HasSum ((fun k : ℕ => (k.factorial : ℝ)⁻¹ * gl_cosTerm r k) ∘ (fun n : ℕ => 2 * n))
      (Real.cos r) := by
    refine (Real.hasSum_cos r).congr_fun fun n => ?_
    simp only [Function.comp_apply, gl_cosTerm]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    simp only [h1, ↓reduceIte, h2, div_eq_inv_mul]
  exact ((hinj.hasSum_iff hzero).mp hcomp).tsum_eq

lemma gl_tsum_sin_odd (r : ℝ) :
    ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * gl_sinTerm r k = Real.sin r := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
  have hzero : ∀ k : ℕ, k ∉ Set.range (fun n : ℕ => 2 * n + 1) →
      (k.factorial : ℝ)⁻¹ * gl_sinTerm r k = 0 := by
    intro k hk
    unfold gl_sinTerm
    have hne : k % 2 ≠ 1 := by
      intro h1
      exact hk ⟨k / 2, by dsimp only; omega⟩
    simp [hne]
  have hcomp : HasSum ((fun k : ℕ => (k.factorial : ℝ)⁻¹ * gl_sinTerm r k) ∘ (fun n : ℕ => 2 * n + 1))
      (Real.sin r) := by
    refine (Real.hasSum_sin r).congr_fun fun n => ?_
    simp only [Function.comp_apply, gl_sinTerm]
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp only [h1, ↓reduceIte, h2, div_eq_inv_mul]
  exact ((hinj.hasSum_iff hzero).mp hcomp).tsum_eq

lemma gl_exp_A0_eq (t : ℝ) : NormedSpace.exp (t • gl_A0) = gl_expA0 t := by
  ext i j
  rw [gl_exp_entry_eq_tsum]
  simp_rw [gl_powA0_eq]
  revert i; refine gl_fin9_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj : j.1 = 0 <;> simp [hj]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj : j.1 = 1 <;> simp [hj]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj : j.1 = 2 <;> simp [hj]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj3 : j.1 = 3
    · simp [hj3, gl_tsum_cos_even]
    · by_cases hj4 : j.1 = 4 <;> simp [hj3, hj4, tsum_neg, gl_tsum_sin_odd]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj3 : j.1 = 3
    · simp [hj3, gl_tsum_sin_odd]
    · by_cases hj4 : j.1 = 4 <;> simp [hj3, hj4, gl_tsum_cos_even]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj5 : j.1 = 5
    · simp [hj5, gl_tsum_cos_even]
    · by_cases hj6 : j.1 = 6 <;> simp [hj5, hj6, tsum_neg, gl_tsum_sin_odd]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj5 : j.1 = 5
    · simp [hj5, gl_tsum_sin_odd]
    · by_cases hj6 : j.1 = 6 <;> simp [hj5, hj6, gl_tsum_cos_even]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj7 : j.1 = 7
    · simp [hj7, gl_tsum_cos_even]
    · by_cases hj8 : j.1 = 8 <;> simp [hj7, hj8, tsum_neg, gl_tsum_sin_odd]
  · dsimp only [gl_powA0, gl_expA0, Matrix.of_apply]
    by_cases hj7 : j.1 = 7
    · simp [hj7, gl_tsum_sin_odd]
    · by_cases hj8 : j.1 = 8 <;> simp [hj7, hj8, gl_tsum_cos_even]

-- Part 4: Rational orthonormal frame u0, u1, u2 in Q^9

def gl_u0Q : Fin 9 → ℚ :=
  ![18/32, 3/32, 1/32, 20/32, 6/32, 2/32, 0, 15/32, 5/32]

def gl_u1Q : Fin 9 → ℚ :=
  ![9/16, 3/32, 1/32, -21/40, 31/80, -3/80, 1/20, 3/160, -79/160]

def gl_u2Q : Fin 9 → ℚ :=
  ![9/16, 3/32, 1/32, 1/200, -261/400, -7/400, -3/50, -1917/4000, 481/4000]

def gl_uQ : Fin 3 → Fin 9 → ℚ
  | 0 => gl_u0Q
  | 1 => gl_u1Q
  | 2 => gl_u2Q

lemma gl_uQ_orthonormal (i j : Fin 3) :
    dotProduct (gl_uQ i) (gl_uQ j) = if i = j then 1 else 0 := by
  revert i j; refine gl_fin3_elim ?_ ?_ ?_ <;> (refine gl_fin3_elim ?_ ?_ ?_ <;>
    (simp only [dotProduct, gl_sum_fin9, gl_uQ, gl_u0Q, gl_u1Q, gl_u2Q];
     norm_num))

lemma gl_expA0_mulVec (t : ℝ) (v : Fin 9 → ℝ) (k : Fin 9) :
    (gl_expA0 t).mulVec v k =
      match k.1 with
      | 0 => v ⟨0, by omega⟩
      | 1 => v ⟨1, by omega⟩
      | 2 => v ⟨2, by omega⟩
      | 3 => Real.cos t * v ⟨3, by omega⟩ - Real.sin t * v ⟨4, by omega⟩
      | 4 => Real.sin t * v ⟨3, by omega⟩ + Real.cos t * v ⟨4, by omega⟩
      | 5 => Real.cos t * v ⟨5, by omega⟩ - Real.sin t * v ⟨6, by omega⟩
      | 6 => Real.sin t * v ⟨5, by omega⟩ + Real.cos t * v ⟨6, by omega⟩
      | 7 => Real.cos (2 * t) * v ⟨7, by omega⟩ - Real.sin (2 * t) * v ⟨8, by omega⟩
      | 8 => Real.sin (2 * t) * v ⟨7, by omega⟩ + Real.cos (2 * t) * v ⟨8, by omega⟩
      | _ => 0 := by
  simp only [Matrix.mulVec, dotProduct, gl_sum_fin9]
  revert k; refine gl_fin9_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [gl_expA0, Matrix.of_apply];
     simp only [OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte,
       zero_mul, one_mul, zero_add, add_zero];
     try ring)

lemma gl_uQ_eq_expA0 (j : Fin 3) :
    (fun k => (gl_uQ j k : ℝ)) = (gl_expA0 ((j.1 : ℝ) * gl_alpha)).mulVec (fun k => (gl_u0Q k : ℝ)) := by
  have hc1 : Real.cos gl_alpha = -3 / 5 := gl_cos_alpha
  have hs1 : Real.sin gl_alpha = 4 / 5 := gl_sin_alpha
  have hc2 : Real.cos (2 * gl_alpha) = -7 / 25 := by
    rw [Real.cos_two_mul, hc1]; norm_num
  have hs2 : Real.sin (2 * gl_alpha) = -24 / 25 := by
    rw [Real.sin_two_mul, hs1, hc1]; norm_num
  have hc4 : Real.cos (2 * (2 * gl_alpha)) = -527 / 625 := by
    rw [Real.cos_two_mul, hc2]; norm_num
  have hs4 : Real.sin (2 * (2 * gl_alpha)) = 336 / 625 := by
    rw [Real.sin_two_mul, hs2, hc2]; norm_num
  ext k
  rw [gl_expA0_mulVec]
  revert j k; refine gl_fin3_elim ?_ ?_ ?_ <;>
    (refine gl_fin9_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [gl_uQ, gl_u0Q, gl_u1Q, gl_u2Q];
       simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, mul_zero,
         Real.cos_zero, Real.sin_zero, hc1, hs1, hc2, hs2, hc4, hs4];
       try norm_num))

-- Return amplitude F(t) = <u0, exp(t A0) u0>
noncomputable def gl_F (t : ℝ) : ℝ :=
  (167 / 512 : ℝ) + (55 / 128 : ℝ) * Real.cos t + (125 / 512 : ℝ) * Real.cos (2 * t)

lemma gl_dot_u0_expA0 (t : ℝ) :
    dotProduct (fun k => (gl_u0Q k : ℝ))
      ((gl_expA0 t).mulVec (fun k => (gl_u0Q k : ℝ))) = gl_F t := by
  simp only [dotProduct, gl_sum_fin9, gl_expA0_mulVec, gl_F, gl_u0Q]
  norm_num
  ring

lemma gl_F_sq_eq_one_imp_sin_zero (t : ℝ) (h : (gl_F t) ^ 2 = 1) :
    Real.sin t = 0 := by
  have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hc2 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hc21 : -1 ≤ Real.cos (2 * t) := Real.neg_one_le_cos (2 * t)
  have hc22 : Real.cos (2 * t) ≤ 1 := Real.cos_le_one (2 * t)
  have hF_low : -(1 : ℝ) < gl_F t := by
    unfold gl_F; linarith
  have hF_eq : gl_F t = 1 := by nlinarith
  have hcos1 : Real.cos t = 1 := by
    unfold gl_F at hF_eq; linarith
  have hsq := Real.sin_sq_add_cos_sq t
  rw [hcos1] at hsq
  nlinarith

-- Part 5: Rational orthogonal matrix R sending u0, u1, u2 -> e0, e1, e2 via Householder reflections

def gl_householder (v : Fin 9 → ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  if dotProduct v v = 0 then 1
  else 1 - (2 / dotProduct v v) • Matrix.of (fun i j => v i * v j)

lemma gl_householder_symm (v : Fin 9 → ℚ) :
    (gl_householder v).transpose = gl_householder v := by
  unfold gl_householder
  split_ifs
  · simp
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, mul_comm]

lemma gl_householder_orth (v : Fin 9 → ℚ) :
    gl_householder v * gl_householder v = 1 := by
  unfold gl_householder
  split_ifs with h0
  · simp
  · ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hsum : ∑ k : Fin 9, (if i = k then (1 : ℚ) else 0) * (if k = j then 1 else 0) =
        if i = j then 1 else 0 := by simp
    have hsum2 : ∑ k : Fin 9, (v i * v k) * (v k * v j) =
        (dotProduct v v) * (v i * v j) := by
      unfold dotProduct
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    calc
      ∑ k : Fin 9,
          ((if i = k then (1 : ℚ) else 0) - 2 / dotProduct v v * (v i * v k)) *
          ((if k = j then (1 : ℚ) else 0) - 2 / dotProduct v v * (v k * v j))
          = (∑ k : Fin 9, (if i = k then (1 : ℚ) else 0) * (if k = j then 1 else 0)) -
            (2 / dotProduct v v) * (∑ k : Fin 9, (if i = k then (1 : ℚ) else 0) * (v k * v j)) -
            (2 / dotProduct v v) * (∑ k : Fin 9, (v i * v k) * (if k = j then 1 else 0)) +
            (2 / dotProduct v v) ^ 2 * (∑ k : Fin 9, (v i * v k) * (v k * v j)) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
      _ = (if i = j then (1 : ℚ) else 0) -
          (2 / dotProduct v v) * (v i * v j) -
          (2 / dotProduct v v) * (v i * v j) +
          (2 / dotProduct v v) ^ 2 * ((dotProduct v v) * (v i * v j)) := by
            rw [hsum, hsum2]
            simp
      _ = if i = j then 1 else 0 := by
            field_simp [h0]
            ring

lemma gl_householder_mulVec (v w : Fin 9 → ℚ) :
    (gl_householder v).mulVec w =
      if dotProduct v v = 0 then w
      else w - (2 * dotProduct v w / dotProduct v v) • v := by
  unfold gl_householder
  split_ifs with h0
  · simp
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
    calc
      ∑ j : Fin 9, ((if i = j then (1 : ℚ) else 0) - 2 / (∑ k, v k * v k) * (v i * v j)) * w j
          = (∑ j : Fin 9, (if i = j then (1 : ℚ) else 0) * w j) -
            (2 / (∑ k, v k * v k) * v i) * (∑ j : Fin 9, v j * w j) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = w i - 2 * (∑ j, v j * w j) / (∑ k, v k * v k) * v i := by
            simp; ring

def gl_eQ (j : Fin 9) : Fin 9 → ℚ := fun i => if i = j then 1 else 0

def gl_H0 : Matrix (Fin 9) (Fin 9) ℚ := gl_householder (gl_u0Q - gl_eQ 0)
def gl_w1 : Fin 9 → ℚ := gl_H0.mulVec gl_u1Q
def gl_H1 : Matrix (Fin 9) (Fin 9) ℚ := gl_householder (gl_w1 - gl_eQ 1)
def gl_w2 : Fin 9 → ℚ := (gl_H1 * gl_H0).mulVec gl_u2Q
def gl_H2 : Matrix (Fin 9) (Fin 9) ℚ := gl_householder (gl_w2 - gl_eQ 2)
def gl_RQ : Matrix (Fin 9) (Fin 9) ℚ := gl_H2 * gl_H1 * gl_H0

lemma gl_householder_send (y e : Fin 9 → ℚ)
    (hy : dotProduct y y = 1) (he : dotProduct e e = 1) :
    (gl_householder (y - e)).mulVec y = e := by
  rw [gl_householder_mulVec]
  split_ifs with h0
  · have hye : dotProduct (y - e) (y - e) = 0 := h0
    ext i
    have hsq : ∀ k, 0 ≤ (y k - e k) ^ 2 := fun k => sq_nonneg _
    have hsum : ∑ k : Fin 9, (y k - e k) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hye
    have hi : (y i - e i) ^ 2 = 0 := by
      have hle : (y i - e i) ^ 2 ≤ ∑ k : Fin 9, (y k - e k) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 9 => (y k - e k) ^ 2)
          (fun k _ => hsq k) (Finset.mem_univ i)
      linarith [hsq i]
    linarith [sq_eq_zero_iff.mp hi]
  · have h1 : dotProduct (y - e) (y - e) = 2 - 2 * dotProduct y e := by
      simp only [dotProduct, Pi.sub_apply] at hy he ⊢
      calc
        ∑ k : Fin 9, (y k - e k) * (y k - e k)
            = (∑ k, y k * y k) + (∑ k, e k * e k) - 2 * ∑ k, y k * e k := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
        _ = 2 - 2 * ∑ k, y k * e k := by rw [hy, he]; ring
    have h2 : dotProduct (y - e) y = 1 - dotProduct y e := by
      simp only [dotProduct, Pi.sub_apply] at hy ⊢
      calc
        ∑ k : Fin 9, (y k - e k) * y k
            = (∑ k, y k * y k) - ∑ k, y k * e k := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
        _ = 1 - ∑ k, y k * e k := by rw [hy]
    have hratio : 2 * dotProduct (y - e) y / dotProduct (y - e) (y - e) = 1 := by
      rw [h1, h2]
      have hne : (1 - dotProduct y e : ℚ) ≠ 0 := by
        intro h; apply h0; rw [h1]; linarith
      have h2eq : (2 - 2 * dotProduct y e : ℚ) = 2 * (1 - dotProduct y e) := by ring
      rw [h2eq]
      exact div_self (mul_ne_zero (by norm_num) hne)
    rw [hratio, one_smul]
    ext i; simp

lemma gl_householder_fix (v w : Fin 9 → ℚ) (h : dotProduct v w = 0) :
    (gl_householder v).mulVec w = w := by
  rw [gl_householder_mulVec]
  split_ifs
  · rfl
  · simp [h]

lemma gl_RQ_orth : gl_RQ * gl_RQ.transpose = 1 ∧ gl_RQ.transpose * gl_RQ = 1 := by
  have h0s : gl_H0.transpose = gl_H0 := gl_householder_symm _
  have h1s : gl_H1.transpose = gl_H1 := gl_householder_symm _
  have h2s : gl_H2.transpose = gl_H2 := gl_householder_symm _
  have h0o : gl_H0 * gl_H0 = 1 := gl_householder_orth _
  have h1o : gl_H1 * gl_H1 = 1 := gl_householder_orth _
  have h2o : gl_H2 * gl_H2 = 1 := gl_householder_orth _
  have hRt : gl_RQ.transpose = gl_H0 * gl_H1 * gl_H2 := by
    unfold gl_RQ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h0s, h1s, h2s, Matrix.mul_assoc]
  constructor
  · rw [hRt]; unfold gl_RQ
    calc
      gl_H2 * gl_H1 * gl_H0 * (gl_H0 * gl_H1 * gl_H2)
          = gl_H2 * gl_H1 * (gl_H0 * gl_H0) * gl_H1 * gl_H2 := by simp [Matrix.mul_assoc]
      _ = gl_H2 * (gl_H1 * gl_H1) * gl_H2 := by rw [h0o]; simp [Matrix.mul_assoc]
      _ = gl_H2 * gl_H2 := by rw [h1o]; simp
      _ = 1 := h2o
  · rw [hRt]; unfold gl_RQ
    calc
      gl_H0 * gl_H1 * gl_H2 * (gl_H2 * gl_H1 * gl_H0)
          = gl_H0 * gl_H1 * (gl_H2 * gl_H2) * gl_H1 * gl_H0 := by simp [Matrix.mul_assoc]
      _ = gl_H0 * (gl_H1 * gl_H1) * gl_H0 := by rw [h2o]; simp [Matrix.mul_assoc]
      _ = gl_H0 * gl_H0 := by rw [h1o]; simp
      _ = 1 := h0o

lemma gl_orth_dotProduct (M : Matrix (Fin 9) (Fin 9) ℚ) (hM : M.transpose * M = 1)
    (x y : Fin 9 → ℚ) :
    dotProduct (M.mulVec x) (M.mulVec y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hM, Matrix.vecMul_one]

lemma gl_RQ_send (j : Fin 3) :
    gl_RQ.mulVec (gl_uQ j) = gl_eQ ⟨j.1, by omega⟩ := by
  have h0s : gl_H0.transpose = gl_H0 := gl_householder_symm _
  have h1s : gl_H1.transpose = gl_H1 := gl_householder_symm _
  have h0o : gl_H0.transpose * gl_H0 = 1 := by rw [h0s]; exact gl_householder_orth _
  have h1o : gl_H1.transpose * gl_H1 = 1 := by rw [h1s]; exact gl_householder_orth _
  have h10o : (gl_H1 * gl_H0).transpose * (gl_H1 * gl_H0) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gl_H1.transpose,
      h1o, Matrix.one_mul, h0o]
  have he : ∀ k : Fin 9, dotProduct (gl_eQ k) (gl_eQ k) = 1 := by
    intro k; simp [gl_eQ, dotProduct]
  have he_ne : ∀ a b : Fin 9, a ≠ b → dotProduct (gl_eQ a) (gl_eQ b) = 0 := by
    intro a b hab
    simp only [gl_eQ, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [hab]
    · simp [hka]
  have hu00 : dotProduct gl_u0Q gl_u0Q = 1 := by simpa [gl_uQ] using gl_uQ_orthonormal 0 0
  have hu11 : dotProduct gl_u1Q gl_u1Q = 1 := by simpa [gl_uQ] using gl_uQ_orthonormal 1 1
  have hu22 : dotProduct gl_u2Q gl_u2Q = 1 := by simpa [gl_uQ] using gl_uQ_orthonormal 2 2
  have hu01 : dotProduct gl_u0Q gl_u1Q = 0 := by simpa [gl_uQ] using gl_uQ_orthonormal 0 1
  have hu02 : dotProduct gl_u0Q gl_u2Q = 0 := by simpa [gl_uQ] using gl_uQ_orthonormal 0 2
  have hu12 : dotProduct gl_u1Q gl_u2Q = 0 := by simpa [gl_uQ] using gl_uQ_orthonormal 1 2
  have hH0_u0 : gl_H0.mulVec gl_u0Q = gl_eQ 0 := gl_householder_send gl_u0Q (gl_eQ 0) hu00 (he 0)
  have hw1_norm : dotProduct gl_w1 gl_w1 = 1 := by
    unfold gl_w1; rw [gl_orth_dotProduct gl_H0 h0o, hu11]
  have hw1_e0 : dotProduct gl_w1 (gl_eQ 0) = 0 := by
    rw [← hH0_u0]; unfold gl_w1; rw [gl_orth_dotProduct gl_H0 h0o, dotProduct_comm, hu01]
  have hH1_e0 : gl_H1.mulVec (gl_eQ 0) = gl_eQ 0 := by
    apply gl_householder_fix
    rw [sub_dotProduct, hw1_e0, he_ne 1 0 (by decide), sub_zero]
  have hH1_w1 : gl_H1.mulVec gl_w1 = gl_eQ 1 :=
    gl_householder_send gl_w1 (gl_eQ 1) hw1_norm (he 1)
  have h10_u0 : (gl_H1 * gl_H0).mulVec gl_u0Q = gl_eQ 0 := by
    rw [← Matrix.mulVec_mulVec, hH0_u0, hH1_e0]
  have h10_u1 : (gl_H1 * gl_H0).mulVec gl_u1Q = gl_eQ 1 := by
    rw [← Matrix.mulVec_mulVec]; exact hH1_w1
  have hw2_norm : dotProduct gl_w2 gl_w2 = 1 := by
    unfold gl_w2; rw [gl_orth_dotProduct (gl_H1 * gl_H0) h10o, hu22]
  have hw2_e0 : dotProduct gl_w2 (gl_eQ 0) = 0 := by
    rw [← h10_u0]; unfold gl_w2
    rw [gl_orth_dotProduct (gl_H1 * gl_H0) h10o, dotProduct_comm, hu02]
  have hw2_e1 : dotProduct gl_w2 (gl_eQ 1) = 0 := by
    rw [← h10_u1]; unfold gl_w2
    rw [gl_orth_dotProduct (gl_H1 * gl_H0) h10o, dotProduct_comm, hu12]
  have hH2_e0 : gl_H2.mulVec (gl_eQ 0) = gl_eQ 0 := by
    apply gl_householder_fix
    rw [sub_dotProduct, hw2_e0, he_ne 2 0 (by decide), sub_zero]
  have hH2_e1 : gl_H2.mulVec (gl_eQ 1) = gl_eQ 1 := by
    apply gl_householder_fix
    rw [sub_dotProduct, hw2_e1, he_ne 2 1 (by decide), sub_zero]
  have hH2_w2 : gl_H2.mulVec gl_w2 = gl_eQ 2 :=
    gl_householder_send gl_w2 (gl_eQ 2) hw2_norm (he 2)
  fin_cases j
  · change gl_RQ.mulVec gl_u0Q = gl_eQ 0
    unfold gl_RQ
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h10_u0, hH2_e0]
  · change gl_RQ.mulVec gl_u1Q = gl_eQ 1
    unfold gl_RQ
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h10_u1, hH2_e1]
  · change gl_RQ.mulVec gl_u2Q = gl_eQ 2
    unfold gl_RQ
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact hH2_w2

-- Rational skew-symmetric matrix B_Q = R * A0_Q * R^T, cleared to integer matrix B_Z

def gl_A0Q : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of fun i j =>
    match i.1 with
    | 3 => if j.1 = 4 then -1 else 0
    | 4 => if j.1 = 3 then 1 else 0
    | 5 => if j.1 = 6 then -1 else 0
    | 6 => if j.1 = 5 then 1 else 0
    | 7 => if j.1 = 8 then -2 else 0
    | 8 => if j.1 = 7 then 2 else 0
    | _ => 0

def gl_BQ : Matrix (Fin 9) (Fin 9) ℚ := gl_RQ * gl_A0Q * gl_RQ.transpose

lemma gl_D_exists : ∃ D : ℕ, 0 < D ∧ ∀ i j : Fin 9, (gl_BQ i j).den ∣ D := by
  refine ⟨∏ i : Fin 9, ∏ j : Fin 9, (gl_BQ i j).den, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (gl_BQ i j).pos
  · intro i j
    exact dvd_trans
      (Finset.dvd_prod_of_mem (fun k : Fin 9 => (gl_BQ i k).den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun r : Fin 9 => ∏ k : Fin 9, (gl_BQ r k).den) (Finset.mem_univ i))

noncomputable def gl_D : ℕ := Classical.choose gl_D_exists

lemma gl_D_pos : 0 < gl_D := (Classical.choose_spec gl_D_exists).1

lemma gl_D_dvd (i j : Fin 9) : (gl_BQ i j).den ∣ gl_D := (Classical.choose_spec gl_D_exists).2 i j

lemma gl_BQ_skew : gl_BQ.transpose = -gl_BQ := by
  have hA0 : gl_A0Q.transpose = -gl_A0Q := by
    ext i j
    exact gl_A0_entry_skew i.1 j.1
  unfold gl_BQ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA0]
  simp [Matrix.mul_assoc]

noncomputable def gl_BZ : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (gl_BQ i j).num * ((gl_D / (gl_BQ i j).den : ℕ) : ℤ)

lemma gl_BZ_cast (i j : Fin 9) :
    ((gl_BZ i j : ℤ) : ℚ) = (gl_D : ℚ) * gl_BQ i j := by
  have hdvd : (gl_BQ i j).den ∣ gl_D := gl_D_dvd i j
  have hden_ne : ((gl_BQ i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gl_BQ i j).den_nz
  simp only [gl_BZ, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
  conv_rhs => rw [← Rat.num_div_den (gl_BQ i j)]
  have hmul : ((gl_D / (gl_BQ i j).den : ℕ) : ℚ) * ((gl_BQ i j).den : ℚ) = (gl_D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  field_simp [hden_ne]
  rw [mul_assoc, hmul]

lemma gl_BZ_skew : (∀ i, gl_BZ i i = 0) ∧ (∀ i j, gl_BZ j i = -gl_BZ i j) := by
  have hcast : ∀ i j, ((gl_BZ i j : ℤ) : ℚ) = (gl_D : ℚ) * gl_BQ i j := gl_BZ_cast
  have hskew := gl_BQ_skew
  constructor
  · intro i
    have h1 : gl_BQ i i = -gl_BQ i i := by
      have := congr_fun (congr_fun hskew i) i
      simpa using this
    have h0 : gl_BQ i i = 0 := by linarith
    have hq : ((gl_BZ i i : ℤ) : ℚ) = 0 := by rw [hcast, h0, mul_zero]
    exact_mod_cast hq
  · intro i j
    have h1 : gl_BQ j i = -gl_BQ i j := by
      have := congr_fun (congr_fun hskew i) j
      simpa using this
    have hq : ((gl_BZ j i : ℤ) : ℚ) = ((-gl_BZ i j : ℤ) : ℚ) := by
      rw [hcast, h1, Int.cast_neg, hcast]; ring
    exact_mod_cast hq

noncomputable def gl_BR : Matrix (Fin 9) (Fin 9) ℝ := gl_BZ.map Int.cast

lemma gl_map_mul {n : Type*} [Fintype n] (A B : Matrix n n ℚ) :
    (A * B).map (Rat.cast (K := ℝ)) = A.map Rat.cast * B.map Rat.cast := by
  ext i j; simp [Matrix.mul_apply]

lemma gl_A0Q_map_cast : gl_A0Q.map (Rat.cast (K := ℝ)) = gl_A0 := by
  ext ⟨p, hp⟩ ⟨q, hq⟩
  simp only [Matrix.map_apply, gl_A0Q, gl_A0, Matrix.of_apply]
  rcases p with _ | _ | _ | _ | _ | _ | _ | _ | _ | p
  · exact Rat.cast_zero
  · exact Rat.cast_zero
  · exact Rat.cast_zero
  · by_cases h : q = 4 <;> simp [h]
  · by_cases h : q = 3 <;> simp [h]
  · by_cases h : q = 6 <;> simp [h]
  · by_cases h : q = 5 <;> simp [h]
  · by_cases h : q = 8 <;> simp [h]
  · by_cases h : q = 7 <;> simp [h]
  · exact Rat.cast_zero

lemma gl_exp_BR_entry (t : ℝ) (h j : Fin 3) :
    NormedSpace.exp (t • gl_BR) ⟨h.1, by omega⟩ ⟨j.1, by omega⟩ =
      gl_F ((gl_D : ℝ) * t - ((h.1 : ℝ) - (j.1 : ℝ)) * gl_alpha) := by
  let RR : Matrix (Fin 9) (Fin 9) ℝ := gl_RQ.map Rat.cast
  have hRR1 : RR * RR.transpose = 1 := by
    have h1 : (gl_RQ * gl_RQ.transpose).map (Rat.cast (K := ℝ)) = (1 : Matrix (Fin 9) (Fin 9) ℚ).map Rat.cast :=
      congr_arg (Matrix.map · Rat.cast) gl_RQ_orth.1
    rw [gl_map_mul, Matrix.transpose_map] at h1
    simpa [RR] using h1
  have hRR2 : RR.transpose * RR = 1 := by
    have h2 : (gl_RQ.transpose * gl_RQ).map (Rat.cast (K := ℝ)) = (1 : Matrix (Fin 9) (Fin 9) ℚ).map Rat.cast :=
      congr_arg (Matrix.map · Rat.cast) gl_RQ_orth.2
    rw [gl_map_mul, Matrix.transpose_map] at h2
    simpa [RR] using h2
  have hBQcast : gl_BQ.map (Rat.cast (K := ℝ)) = RR * gl_A0 * RR.transpose := by
    change (gl_RQ * gl_A0Q * gl_RQ.transpose).map (Rat.cast (K := ℝ)) = RR * gl_A0 * RR.transpose
    rw [gl_map_mul, gl_map_mul, Matrix.transpose_map, gl_A0Q_map_cast]
  have hBR_eq : gl_BR = (gl_D : ℝ) • (RR * gl_A0 * RR.transpose) := by
    rw [← hBQcast]
    ext a b
    have hr := congr_arg (Rat.cast (K := ℝ)) (gl_BZ_cast a b)
    simpa [gl_BR] using hr
  have hinter : (t • gl_BR) * RR = RR * (((gl_D : ℝ) * t) • gl_A0) := by
    rw [hBR_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hRR2, Matrix.mul_one, smul_smul, mul_comm t (gl_D : ℝ), Matrix.mul_smul]
  have hexp_inter := gl_exp_intertwine (t • gl_BR) (((gl_D : ℝ) * t) • gl_A0) RR hinter
  have hexp_BR : NormedSpace.exp (t • gl_BR) = RR * gl_expA0 ((gl_D : ℝ) * t) * RR.transpose := by
    calc
      NormedSpace.exp (t • gl_BR) = NormedSpace.exp (t • gl_BR) * (RR * RR.transpose) := by
        rw [hRR1, Matrix.mul_one]
      _ = (NormedSpace.exp (t • gl_BR) * RR) * RR.transpose := by rw [Matrix.mul_assoc]
      _ = (RR * NormedSpace.exp (((gl_D : ℝ) * t) • gl_A0)) * RR.transpose := by rw [hexp_inter]
      _ = RR * gl_expA0 ((gl_D : ℝ) * t) * RR.transpose := by rw [gl_exp_A0_eq]
  have hRu : ∀ i : Fin 3,
      RR.transpose.mulVec (fun k => if k = ⟨i.1, by omega⟩ then (1 : ℝ) else 0) =
        fun k => (gl_uQ i k : ℝ) := by
    intro i
    have hsend := gl_RQ_send i
    have hRsend : RR.mulVec (fun k => (gl_uQ i k : ℝ)) =
        fun k => if k = ⟨i.1, by omega⟩ then (1 : ℝ) else 0 := by
      ext k
      have := congr_arg (Rat.cast (K := ℝ)) (congr_fun hsend k)
      simpa [RR, gl_eQ, Matrix.mulVec, dotProduct, apply_ite] using this
    rw [← hRsend, Matrix.mulVec_mulVec, hRR2, Matrix.one_mulVec]
  have hentry : NormedSpace.exp (t • gl_BR) ⟨h.1, by omega⟩ ⟨j.1, by omega⟩ =
      dotProduct (fun k => (gl_uQ h k : ℝ))
        ((gl_expA0 ((gl_D : ℝ) * t)).mulVec (fun k => (gl_uQ j k : ℝ))) := by
    rw [hexp_BR]
    let eh : Fin 9 → ℝ := fun k => if k = ⟨h.1, by omega⟩ then 1 else 0
    let ej : Fin 9 → ℝ := fun k => if k = ⟨j.1, by omega⟩ then 1 else 0
    have hlhs : (RR * gl_expA0 ((gl_D : ℝ) * t) * RR.transpose) ⟨h.1, by omega⟩ ⟨j.1, by omega⟩ =
        dotProduct eh ((RR * gl_expA0 ((gl_D : ℝ) * t) * RR.transpose).mulVec ej) := by
      simp [eh, ej, Matrix.mulVec, dotProduct]
    rw [hlhs, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRu h, hRu j]
  rw [hentry, gl_uQ_eq_expA0 h, gl_uQ_eq_expA0 j]
  have hprod : (gl_expA0 ((h.1 : ℝ) * gl_alpha)).transpose *
      gl_expA0 ((gl_D : ℝ) * t) * gl_expA0 ((j.1 : ℝ) * gl_alpha) =
      gl_expA0 ((gl_D : ℝ) * t - ((h.1 : ℝ) - (j.1 : ℝ)) * gl_alpha) := by
    have htA0 : gl_A0.transpose = -gl_A0 := gl_A0_transpose
    rw [← gl_exp_A0_eq, ← gl_exp_A0_eq, ← gl_exp_A0_eq, ← gl_exp_A0_eq,
      ← Matrix.exp_transpose, Matrix.transpose_smul, htA0, smul_neg, ← neg_smul]
    have hcomm1 : (-((h.1 : ℝ) * gl_alpha) • gl_A0) * (((gl_D : ℝ) * t) • gl_A0) =
        (((gl_D : ℝ) * t) • gl_A0) * (-((h.1 : ℝ) * gl_alpha) • gl_A0) := by
      simp [smul_smul, mul_comm]
    rw [← gl_exp_add_comm _ _ hcomm1, ← add_smul]
    have hcomm2 : ((-((h.1 : ℝ) * gl_alpha) + (gl_D : ℝ) * t) • gl_A0) *
        (((j.1 : ℝ) * gl_alpha) • gl_A0) =
        (((j.1 : ℝ) * gl_alpha) • gl_A0) *
        ((-((h.1 : ℝ) * gl_alpha) + (gl_D : ℝ) * t) • gl_A0) := by
      simp [smul_smul, mul_comm]
    rw [← gl_exp_add_comm _ _ hcomm2, ← add_smul]
    congr 2
    ring
  have hre : dotProduct ((gl_expA0 ((h.1 : ℝ) * gl_alpha)).mulVec (fun k => (gl_u0Q k : ℝ)))
      ((gl_expA0 ((gl_D : ℝ) * t)).mulVec
        ((gl_expA0 ((j.1 : ℝ) * gl_alpha)).mulVec (fun k => (gl_u0Q k : ℝ)))) =
      dotProduct (fun k => (gl_u0Q k : ℝ))
        (((gl_expA0 ((h.1 : ℝ) * gl_alpha)).transpose *
          gl_expA0 ((gl_D : ℝ) * t) * gl_expA0 ((j.1 : ℝ) * gl_alpha)).mulVec
            (fun k => (gl_u0Q k : ℝ))) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  rw [hre, hprod, gl_dot_u0_expA0]

-- Part 6: Cartesian square M on Fin 9 x Fin 9 and biregular unweighted oriented blowup Y

noncomputable def gl_M : Matrix (Fin 9 × Fin 9) (Fin 9 × Fin 9) ℤ :=
  Matrix.of fun u v =>
    (if u.2 = v.2 then gl_BZ u.1 v.1 else 0) +
    (if u.1 = v.1 then gl_BZ u.2 v.2 else 0)

lemma gl_M_skew : (∀ u, gl_M u u = 0) ∧ (∀ u v, gl_M v u = -gl_M u v) := by
  constructor
  · intro u; simp [gl_M, gl_BZ_skew.1]
  · intro u v
    simp only [gl_M, Matrix.of_apply]
    by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2
    · simp [h1, h2, gl_BZ_skew.1]
    · simp only [h1, h2, ↓reduceIte, zero_add, eq_comm]; rw [gl_BZ_skew.2]
    · simp only [h1, h2, ↓reduceIte, add_zero, eq_comm]; rw [gl_BZ_skew.2]
    · simp [h1, h2, eq_comm]

def gl_isDiag (u : Fin 9 × Fin 9) : Prop :=
  u.1 = u.2 ∧ u.1.1 < 3

instance : DecidablePred gl_isDiag := fun u => inferInstanceAs (Decidable (u.1 = u.2 ∧ u.1.1 < 3))

lemma gl_M_diag_zero {u v : Fin 9 × Fin 9} (hu : gl_isDiag u) (hv : gl_isDiag v) :
    gl_M u v = 0 := by
  by_cases huv : u = v
  · subst huv; exact gl_M_skew.1 u
  · have h1 : u.1 ≠ v.1 := by
      intro heq
      exact huv (Prod.ext heq (by rw [← hu.1, ← hv.1, heq]))
    have h2 : u.2 ≠ v.2 := by
      rw [← hu.1, ← hv.1]; exact h1
    simp [gl_M, h1, h2]

noncomputable def gl_c (v : Fin 9 × Fin 9) : ℕ :=
  if gl_isDiag v then 1
  else if v.1.1 < 3 ∧ gl_BZ v.2 v.1 ≠ 0 then (gl_BZ v.2 v.1).natAbs
  else if v.2.1 < 3 ∧ gl_BZ v.1 v.2 ≠ 0 then (gl_BZ v.1 v.2).natAbs
  else 1

lemma gl_c_pos (v : Fin 9 × Fin 9) : 0 < gl_c v := by
  unfold gl_c
  split_ifs with h1 h2 h3
  · omega
  · exact Int.natAbs_pos.mpr h2.2
  · exact Int.natAbs_pos.mpr h3.2
  · omega

lemma gl_c_eq_weight_of_diag {u v : Fin 9 × Fin 9} (hu : gl_isDiag u) (hne : gl_M u v ≠ 0) :
    gl_c v = (gl_M u v).natAbs := by
  have hv : ¬ gl_isDiag v := fun hv => hne (gl_M_diag_zero hu hv)
  have hu12 : u.1 = u.2 := hu.1
  have hu3 : u.1.1 < 3 := hu.2
  by_cases h1 : u.1 = v.1
  · have h2 : u.2 ≠ v.2 := by
      intro h2; apply hne
      have : u = v := Prod.ext h1 h2
      rw [this]; exact gl_M_skew.1 v
    have hM : gl_M u v = gl_BZ u.2 v.2 := by simp [gl_M, h1, h2]
    have hBne : gl_BZ v.2 v.1 ≠ 0 := by
      rw [← h1, hu12, gl_BZ_skew.2]; intro h0; apply hne; rw [hM]; omega
    unfold gl_c
    rw [ite_eq_right_iff.mpr (fun h => absurd h hv),
      ite_eq_left_iff.mpr (fun h => absurd ⟨by rwa [← h1], hBne⟩ h),
      hM, ← h1, hu12, gl_BZ_skew.2, Int.natAbs_neg]
  · have h2 : u.2 = v.2 := by
      by_contra h2
      apply hne; simp [gl_M, h1, h2]
    have hM : gl_M u v = gl_BZ u.1 v.1 := by simp [gl_M, h1, h2]
    have hBne : gl_BZ v.1 v.2 ≠ 0 := by
      rw [← h2, ← hu12, gl_BZ_skew.2]; intro h0; apply hne; rw [hM]; omega
    unfold gl_c
    rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    by_cases hv1 : v.1.1 < 3 ∧ gl_BZ v.2 v.1 ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hv1 h), hM, ← h2, ← hu12]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv1),
        ite_eq_left_iff.mpr (fun h => absurd ⟨by rwa [← h2, ← hu12], hBne⟩ h),
        hM, ← h2, ← hu12, gl_BZ_skew.2, Int.natAbs_neg]

lemma gl_r_exists : ∃ r : ℕ, 0 < r ∧ (∀ v, gl_c v ∣ r) ∧ (∀ u v, (gl_M u v).natAbs ≤ r) := by
  let wmax : ℕ := Finset.univ.sup (fun p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) => (gl_M p.1 p.2).natAbs)
  let prodC : ℕ := ∏ v : Fin 9 × Fin 9, gl_c v
  have hprod_pos : 0 < prodC := Finset.prod_pos fun v _ => gl_c_pos v
  refine ⟨(max 2 wmax) * prodC, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 wmax)) hprod_pos
  · intro v
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) _
  · intro u v
    have h1 : (gl_M u v).natAbs ≤ wmax :=
      Finset.le_sup (f := fun p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) => (gl_M p.1 p.2).natAbs)
        (Finset.mem_univ (u, v))
    have h2 : 1 ≤ prodC := Nat.succ_le_of_lt hprod_pos
    calc (gl_M u v).natAbs ≤ max 2 wmax := le_trans h1 (le_max_right _ _)
      _ = max 2 wmax * 1 := (mul_one _).symm
      _ ≤ max 2 wmax * prodC := Nat.mul_le_mul_left _ h2

noncomputable def gl_r : ℕ := Classical.choose gl_r_exists

lemma gl_r_pos : 0 < gl_r := (Classical.choose_spec gl_r_exists).1

lemma gl_c_dvd_r (v : Fin 9 × Fin 9) : gl_c v ∣ gl_r := (Classical.choose_spec gl_r_exists).2.1 v

lemma gl_w_le_r (u v : Fin 9 × Fin 9) : (gl_M u v).natAbs ≤ gl_r :=
  (Classical.choose_spec gl_r_exists).2.2 u v

noncomputable def gl_s (v : Fin 9 × Fin 9) : ℕ :=
  if gl_isDiag v then 1 else gl_r * gl_c v

lemma gl_s_pos (v : Fin 9 × Fin 9) : 0 < gl_s v := by
  unfold gl_s
  split_ifs
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos gl_r_pos (gl_c_pos v)

-- Biregular block degree d_{uv} = r * w_{uv} * s_v / s_u
noncomputable def gl_deg (u v : Fin 9 × Fin 9) : ℕ :=
  gl_r * (gl_M u v).natAbs * gl_s v / gl_s u

lemma gl_deg_mul_s {u v : Fin 9 × Fin 9} (hne : gl_M u v ≠ 0) :
    gl_deg u v * gl_s u = gl_r * (gl_M u v).natAbs * gl_s v := by
  unfold gl_deg
  apply Nat.div_mul_cancel
  unfold gl_s
  by_cases hu : gl_isDiag u <;> by_cases hv : gl_isDiag v <;> simp only [hu, hv, ↓reduceIte]
  · exact one_dvd _
  · exact one_dvd _
  · have hcu : gl_c u = (gl_M u v).natAbs := by
      have hne' : gl_M v u ≠ 0 := by rw [gl_M_skew.2]; exact neg_ne_zero.mpr hne
      rw [gl_c_eq_weight_of_diag hv hne', gl_M_skew.2, Int.natAbs_neg]
    rw [hcu]; exact dvd_mul_right _ _
  · have hdvd : gl_c u ∣ gl_r := gl_c_dvd_r u
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k * (gl_M u v).natAbs * gl_c v, ?_⟩
    calc gl_r * (gl_M u v).natAbs * (gl_r * gl_c v)
        = (gl_c u * k) * (gl_M u v).natAbs * (gl_r * gl_c v) := by rw [← hk]
      _ = (gl_r * gl_c u) * (k * (gl_M u v).natAbs * gl_c v) := by ring

lemma gl_deg_le_sq {u v : Fin 9 × Fin 9} (hne : gl_M u v ≠ 0) :
    gl_deg u v ≤ (gl_s v) ^ 2 := by
  have hmul := gl_deg_mul_s hne
  have hsu := gl_s_pos u
  have hcap : gl_r * (gl_M u v).natAbs ≤ gl_s u * gl_s v := by
    unfold gl_s
    by_cases hu : gl_isDiag u <;> by_cases hv : gl_isDiag v <;> simp only [hu, hv, ↓reduceIte]
    · exfalso; exact hne (gl_M_diag_zero hu hv)
    · rw [gl_c_eq_weight_of_diag hu hne, one_mul]
    · have hne' : gl_M v u ≠ 0 := by rw [gl_M_skew.2]; exact neg_ne_zero.mpr hne
      rw [gl_c_eq_weight_of_diag hv hne', gl_M_skew.2, Int.natAbs_neg, mul_one]
    · have h1 : (gl_M u v).natAbs ≤ gl_r := gl_w_le_r u v
      have h2 : 1 ≤ gl_c u * gl_c v := Nat.mul_pos (gl_c_pos u) (gl_c_pos v)
      calc gl_r * (gl_M u v).natAbs
          ≤ gl_r * gl_r := Nat.mul_le_mul_left gl_r h1
        _ = (gl_r * gl_r) * 1 := (mul_one _).symm
        _ ≤ (gl_r * gl_r) * (gl_c u * gl_c v) := Nat.mul_le_mul_left _ h2
        _ = (gl_r * gl_c u) * (gl_r * gl_c v) := by ring
  have hle : gl_deg u v * gl_s u ≤ (gl_s v) ^ 2 * gl_s u := by
    calc gl_deg u v * gl_s u
        = gl_r * (gl_M u v).natAbs * gl_s v := hmul
      _ ≤ (gl_s u * gl_s v) * gl_s v := Nat.mul_le_mul_right (gl_s v) hcap
      _ = (gl_s v) ^ 2 * gl_s u := by ring
  exact Nat.le_of_mul_le_mul_right hle hsu

-- Explicit biregular bipartite incidence on Fin (s u ^ 2) x Fin (s v ^ 2)
def gl_bireg (mU mV dUV : ℕ) (i : Fin mU) (k : Fin mV) : Prop :=
  ∃ j : Fin dUV, (i.1 * dUV + j.1) % mV = k.1

instance (mU mV dUV : ℕ) (i : Fin mU) (k : Fin mV) : Decidable (gl_bireg mU mV dUV i k) :=
  inferInstanceAs (Decidable (∃ j : Fin dUV, (i.1 * dUV + j.1) % mV = k.1))

lemma gl_bireg_row_card {mU mV dUV : ℕ} (hd : dUV ≤ mV) (hmV : 0 < mV) (i : Fin mU) :
    (Finset.univ.filter (fun k : Fin mV => gl_bireg mU mV dUV i k)).card = dUV := by
  let f : Fin dUV → Fin mV := fun j => ⟨(i.1 * dUV + j.1) % mV, Nat.mod_lt _ hmV⟩
  have hinj : Function.Injective f := by
    intro j1 j2 heq
    have hmod : (i.1 * dUV + j1.1) % mV = (i.1 * dUV + j2.1) % mV := congr_arg Fin.val heq
    have hlt1 : j1.1 < mV := lt_of_lt_of_le j1.2 hd
    have hlt2 : j2.1 < mV := lt_of_lt_of_le j2.2 hd
    ext
    have hmod' : (i.1 * dUV + j1.1) ≡ (i.1 * dUV + j2.1) [MOD mV] := hmod
    have hsub : j1.1 ≡ j2.1 [MOD mV] := Nat.ModEq.add_left_cancel' (i.1 * dUV) hmod'
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hsub
  have himg : Finset.univ.filter (fun k : Fin mV => gl_bireg mU mV dUV i k) =
      Finset.univ.image f := by
    ext k
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, gl_bireg]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

lemma gl_bireg_col_card {mU mV dUV dVU : ℕ} (hd : dUV ≤ mV) (hmV : 0 < mV)
    (hbal : mU * dUV = mV * dVU) (k : Fin mV) :
    (Finset.univ.filter (fun i : Fin mU => gl_bireg mU mV dUV i k)).card = dVU := by
  by_cases hd0 : dUV = 0
  · subst hd0
    have hVU0 : dVU = 0 := by
      have h0 : mV * dVU = 0 := by rw [← hbal, mul_zero]
      exact (Nat.mul_eq_zero.mp h0).resolve_left (Nat.ne_of_gt hmV)
    subst hVU0
    simp [gl_bireg]
  · have hdpos : 0 < dUV := Nat.pos_of_ne_zero hd0
    let g : Fin dVU → Fin mU := fun q =>
      ⟨(q.1 * mV + k.1) / dUV, by
        rw [Nat.div_lt_iff_lt_mul hdpos, hbal]
        have hq : q.1 + 1 ≤ dVU := q.2
        calc q.1 * mV + k.1 < q.1 * mV + mV := Nat.add_lt_add_left k.2 _
          _ = (q.1 + 1) * mV := by ring
          _ ≤ dVU * mV := Nat.mul_le_mul_right mV hq
          _ = mV * dVU := mul_comm _ _⟩
    have hinj : Function.Injective g := by
      intro q1 q2 heq
      have hdiv : (q1.1 * mV + k.1) / dUV = (q2.1 * mV + k.1) / dUV := congr_arg Fin.val heq
      have hlt : ∀ a b, a < b → (a * mV + k.1) / dUV < (b * mV + k.1) / dUV := by
        intro a b hab
        have hdiff : (a * mV + k.1) + dUV ≤ b * mV + k.1 := by
          have hab1 : a + 1 ≤ b := hab
          calc a * mV + k.1 + dUV ≤ a * mV + k.1 + mV := Nat.add_le_add_left hd _
            _ = (a + 1) * mV + k.1 := by ring
            _ ≤ b * mV + k.1 := Nat.add_le_add_right (Nat.mul_le_mul_right mV hab1) _
        have := Nat.div_le_div_right (c := dUV) hdiff
        rw [Nat.add_div_right _ hdpos] at this
        omega
      ext
      rcases lt_trichotomy q1.1 q2.1 with hlt1 | heq1 | hgt1
      · exact absurd hdiv (ne_of_lt (hlt _ _ hlt1))
      · exact heq1
      · exact absurd hdiv (ne_of_gt (hlt _ _ hgt1))
    have himg : Finset.univ.filter (fun i : Fin mU => gl_bireg mU mV dUV i k) =
        Finset.univ.image g := by
      ext i
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, gl_bireg]
      constructor
      · rintro ⟨j, hj⟩
        have hlt : i.1 * dUV + j.1 < mV * dVU := by
          rw [← hbal]
          have hi1 : i.1 + 1 ≤ mU := i.2
          calc i.1 * dUV + j.1 < i.1 * dUV + dUV := Nat.add_lt_add_left j.2 _
            _ = (i.1 + 1) * dUV := by ring
            _ ≤ mU * dUV := Nat.mul_le_mul_right dUV hi1
        let q : ℕ := (i.1 * dUV + j.1) / mV
        have hq_lt : q < dVU := by
          rw [Nat.div_lt_iff_lt_mul hmV]; linarith
        refine ⟨⟨q, hq_lt⟩, ?_⟩
        ext
        simp only [g]
        have hdivmod := Nat.div_add_mod (i.1 * dUV + j.1) mV
        rw [hj] at hdivmod
        have hqeq : q * mV + k.1 = i.1 * dUV + j.1 := by
          change ((i.1 * dUV + j.1) / mV) * mV + k.1 = i.1 * dUV + j.1
          linarith
        rw [hqeq, mul_comm i.1 dUV, Nat.mul_add_div hdpos, Nat.div_eq_of_lt j.2, add_zero]
      · rintro ⟨q, rfl⟩
        have hrem : (q.1 * mV + k.1) % dUV < dUV := Nat.mod_lt _ hdpos
        refine ⟨⟨(q.1 * mV + k.1) % dUV, hrem⟩, ?_⟩
        have hdivmod := Nat.div_add_mod (q.1 * mV + k.1) dUV
        simp only [g]
        have hmul : (q.1 * mV + k.1) / dUV * dUV + (q.1 * mV + k.1) % dUV = q.1 * mV + k.1 := by
          linarith
        rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2]
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

-- Linear order on Fin 9 x Fin 9 via lex
def gl_idx (v : Fin 9 × Fin 9) : ℕ := v.1.1 * 9 + v.2.1

lemma gl_idx_inj : Function.Injective gl_idx := by
  intro u v h
  unfold gl_idx at h
  ext <;> omega

-- Vertex type W = Sigma v, Fin (s v ^ 2)
abbrev gl_W : Type := Σ v : Fin 9 × Fin 9, Fin ((gl_s v) ^ 2)

def gl_sgn (z : ℤ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

lemma gl_sgn_neg (z : ℤ) : gl_sgn (-z) = -gl_sgn z := by
  unfold gl_sgn; split_ifs <;> first | (exfalso; omega) | norm_num

lemma gl_sgn_mul_abs (z : ℤ) : gl_sgn z * ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by
  unfold gl_sgn
  split_ifs with h1 h2
  · have hz : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (le_of_lt h1)
    have hr : ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by rw [← Int.cast_natCast, hz]
    linarith
  · have hz : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt h2)
    have hr : ((z.natAbs : ℕ) : ℝ) = -(z : ℝ) := by rw [← Int.cast_natCast, hz, Int.cast_neg]
    linarith
  · have hz : z = 0 := by omega
    subst hz; simp

noncomputable def gl_AY : Matrix gl_W gl_W ℝ :=
  Matrix.of fun x y =>
    if gl_M x.1 y.1 = 0 then 0
    else if gl_idx x.1 < gl_idx y.1 then
      if gl_bireg ((gl_s x.1) ^ 2) ((gl_s y.1) ^ 2) (gl_deg x.1 y.1) x.2 y.2 then
        gl_sgn (gl_M x.1 y.1)
      else 0
    else
      if gl_bireg ((gl_s y.1) ^ 2) ((gl_s x.1) ^ 2) (gl_deg y.1 x.1) y.2 x.2 then
        gl_sgn (gl_M x.1 y.1)
      else 0

lemma gl_AY_oriented :
    (∀ x, gl_AY x x = 0) ∧
    (∀ x y, gl_AY y x = -gl_AY x y) ∧
    (∀ x y, gl_AY x y = 0 ∨ gl_AY x y = 1 ∨ gl_AY x y = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; simp [gl_AY, gl_M_skew.1]
  · intro x y
    simp only [gl_AY, Matrix.of_apply]
    by_cases h0 : gl_M x.1 y.1 = 0
    · have h0' : gl_M y.1 x.1 = 0 := by rw [gl_M_skew.2, h0]; simp
      simp [h0, h0']
    · have h0' : gl_M y.1 x.1 ≠ 0 := by rw [gl_M_skew.2]; exact neg_ne_zero.mpr h0
      have hne : x.1 ≠ y.1 := by intro heq; rw [heq] at h0; exact h0 (gl_M_skew.1 _)
      have hidx_ne : gl_idx x.1 ≠ gl_idx y.1 := fun h => hne (gl_idx_inj h)
      simp only [h0', h0, ↓reduceIte]
      rw [gl_M_skew.2, gl_sgn_neg]
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have hnot : ¬ gl_idx y.1 < gl_idx x.1 := not_lt.mpr (le_of_lt hlt)
        simp only [hnot, hlt, ↓reduceIte]
        split_ifs <;> simp
      · have hnot : ¬ gl_idx x.1 < gl_idx y.1 := not_lt.mpr (le_of_lt hgt)
        simp only [hgt, hnot, ↓reduceIte]
        split_ifs <;> simp
  · intro x y
    simp only [gl_AY, Matrix.of_apply]
    split_ifs
    · left; rfl
    · unfold gl_sgn; split_ifs <;> simp
    · left; rfl
    · unfold gl_sgn; split_ifs <;> simp
    · left; rfl

noncomputable def gl_Q : Matrix gl_W (Fin 9 × Fin 9) ℝ :=
  Matrix.of fun x v => if x.1 = v then (gl_s v : ℝ)⁻¹ else 0

noncomputable def gl_MR : Matrix (Fin 9 × Fin 9) (Fin 9 × Fin 9) ℝ :=
  gl_M.map Int.cast

lemma gl_AY_intertwine : gl_AY * gl_Q = gl_Q * ((gl_r : ℝ) • gl_MR) := by
  ext x v
  simp only [Matrix.mul_apply, gl_Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hrhs : ∑ u : Fin 9 × Fin 9, (if x.1 = u then (gl_s u : ℝ)⁻¹ else 0) * ((gl_r : ℝ) * gl_MR u v) =
      (gl_s x.1 : ℝ)⁻¹ * ((gl_r : ℝ) * gl_MR x.1 v) := by
    simp
  rw [hrhs]
  have hlhs : ∑ y : gl_W, gl_AY x y * (if y.1 = v then (gl_s v : ℝ)⁻¹ else 0) =
      (∑ k : Fin ((gl_s v) ^ 2), gl_AY x ⟨v, k⟩) * (gl_s v : ℝ)⁻¹ := by
    rw [Fintype.sum_sigma, Finset.sum_mul]
    calc
      ∑ u : Fin 9 × Fin 9, ∑ k : Fin ((gl_s u) ^ 2),
          gl_AY x ⟨u, k⟩ * (if u = v then (gl_s v : ℝ)⁻¹ else 0)
          = ∑ u : Fin 9 × Fin 9, if u = v then
              ∑ k : Fin ((gl_s u) ^ 2), gl_AY x ⟨u, k⟩ * (gl_s v : ℝ)⁻¹
            else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              split_ifs <;> simp
      _ = ∑ k : Fin ((gl_s v) ^ 2), gl_AY x ⟨v, k⟩ * (gl_s v : ℝ)⁻¹ := by simp
  rw [hlhs]
  by_cases h0 : gl_M x.1 v = 0
  · have hMR0 : gl_MR x.1 v = 0 := by simp [gl_MR, h0]
    rw [hMR0, mul_zero, mul_zero]
    have hsum0 : ∑ k : Fin ((gl_s v) ^ 2), gl_AY x ⟨v, k⟩ = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [gl_AY, h0]
    rw [hsum0, zero_mul]
  · have hne_v : x.1 ≠ v := by intro heq; subst heq; exact h0 (gl_M_skew.1 _)
    have hidx_ne : gl_idx x.1 ≠ gl_idx v := fun h => hne_v (gl_idx_inj h)
    have hdeg_sum : ∑ k : Fin ((gl_s v) ^ 2), gl_AY x ⟨v, k⟩ =
        (gl_deg x.1 v : ℝ) * gl_sgn (gl_M x.1 v) := by
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have hcard := gl_bireg_row_card (mU := (gl_s x.1) ^ 2) (mV := (gl_s v) ^ 2)
          (gl_deg_le_sq h0) (pow_pos (gl_s_pos v) 2) x.2
        have hstep : ∑ k : Fin ((gl_s v) ^ 2), gl_AY x ⟨v, k⟩ =
            ∑ k : Fin ((gl_s v) ^ 2),
              if gl_bireg ((gl_s x.1) ^ 2) ((gl_s v) ^ 2) (gl_deg x.1 v) x.2 k then
                gl_sgn (gl_M x.1 v) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [gl_AY, h0, hlt]
        rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hcard]
      · have h0' : gl_M v x.1 ≠ 0 := by rw [gl_M_skew.2]; exact neg_ne_zero.mpr h0
        have hbal : (gl_s v) ^ 2 * gl_deg v x.1 = (gl_s x.1) ^ 2 * gl_deg x.1 v := by
          have hm1 := gl_deg_mul_s h0'
          have hm2 := gl_deg_mul_s h0
          rw [gl_M_skew.2, Int.natAbs_neg] at hm1
          calc (gl_s v) ^ 2 * gl_deg v x.1
              = gl_s v * (gl_deg v x.1 * gl_s v) := by ring
            _ = gl_s v * (gl_r * (gl_M x.1 v).natAbs * gl_s x.1) := by rw [hm1]
            _ = gl_s x.1 * (gl_r * (gl_M x.1 v).natAbs * gl_s v) := by ring
            _ = gl_s x.1 * (gl_deg x.1 v * gl_s x.1) := by rw [← hm2]
            _ = (gl_s x.1) ^ 2 * gl_deg x.1 v := by ring
        have hcard := gl_bireg_col_card (mU := (gl_s v) ^ 2) (mV := (gl_s x.1) ^ 2)
          (gl_deg_le_sq h0') (pow_pos (gl_s_pos x.1) 2) hbal x.2
        have hnot : ¬ gl_idx x.1 < gl_idx v := not_lt.mpr (le_of_lt hgt)
        have hstep : ∑ k : Fin ((gl_s v) ^ 2), gl_AY x ⟨v, k⟩ =
            ∑ k : Fin ((gl_s v) ^ 2),
              if gl_bireg ((gl_s v) ^ 2) ((gl_s x.1) ^ 2) (gl_deg v x.1) k x.2 then
                gl_sgn (gl_M x.1 v) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [gl_AY, h0, hnot]
        rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hcard]
    rw [hdeg_sum]
    have hmul : (gl_deg x.1 v : ℝ) * (gl_s x.1 : ℝ) =
        (gl_r : ℝ) * ((gl_M x.1 v).natAbs : ℝ) * (gl_s v : ℝ) := by
      exact_mod_cast gl_deg_mul_s h0
    have hsu_ne : (gl_s x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (gl_s_pos x.1))
    have hsv_ne : (gl_s v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (gl_s_pos v))
    have hMR : gl_MR x.1 v = gl_sgn (gl_M x.1 v) * ((gl_M x.1 v).natAbs : ℝ) := by
      simp only [gl_MR, Matrix.map_apply]
      exact (gl_sgn_mul_abs _).symm
    rw [hMR]
    field_simp [hsu_ne, hsv_ne]
    calc
      (gl_deg x.1 v : ℝ) * gl_sgn (gl_M x.1 v) * (gl_s x.1 : ℝ)
          = gl_sgn (gl_M x.1 v) * ((gl_deg x.1 v : ℝ) * (gl_s x.1 : ℝ)) := by ring
      _ = gl_sgn (gl_M x.1 v) * ((gl_r : ℝ) * ((gl_M x.1 v).natAbs : ℝ) * (gl_s v : ℝ)) := by
            rw [hmul]
      _ = gl_sgn (gl_M x.1 v) * (gl_s v : ℝ) * (gl_r : ℝ) * ((gl_M x.1 v).natAbs : ℝ) := by ring

-- Exponential of Cartesian square MR = B (x) I + I (x) B

def gl_leftHom (X : Matrix (Fin 9) (Fin 9) ℝ) : Matrix (Fin 9 × Fin 9) (Fin 9 × Fin 9) ℝ :=
  Matrix.of fun u v => if u.2 = v.2 then X u.1 v.1 else 0

def gl_rightHom (X : Matrix (Fin 9) (Fin 9) ℝ) : Matrix (Fin 9 × Fin 9) (Fin 9 × Fin 9) ℝ :=
  Matrix.of fun u v => if u.1 = v.1 then X u.2 v.2 else 0

lemma gl_exp_leftHom (X : Matrix (Fin 9) (Fin 9) ℝ) :
    NormedSpace.exp (gl_leftHom X) = gl_leftHom (NormedSpace.exp X) := by
  have hpow : ∀ k : ℕ, (gl_leftHom X) ^ k = gl_leftHom (X ^ k) := by
    intro k
    induction k with
    | zero =>
      ext u v; simp [gl_leftHom, Matrix.one_apply, Prod.ext_iff]
      by_cases h : u.2 = v.2 <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp only [Matrix.mul_apply, gl_leftHom, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      by_cases h2 : u.2 = v.2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : u.2 = b
        · subst hb; simp [h2]
        · simp [hb]
  let f : Matrix (Fin 9) (Fin 9) ℝ →+ Matrix (Fin 9 × Fin 9) (Fin 9 × Fin 9) ℝ :=
    { toFun := gl_leftHom
      map_zero' := by ext u v; simp [gl_leftHom]
      map_add' := by intro A B; ext u v; by_cases h : u.2 = v.2 <;> simp [gl_leftHom, h] }
  have hcont : Continuous f :=
    continuous_pi fun u => continuous_pi fun v => by
      by_cases h : u.2 = v.2
      · change Continuous (fun X : Matrix (Fin 9) (Fin 9) ℝ => if u.2 = v.2 then X u.1 v.1 else 0)
        simp only [h, ↓reduceIte]; fun_prop
      · change Continuous (fun X : Matrix (Fin 9) (Fin 9) ℝ => if u.2 = v.2 then X u.1 v.1 else 0)
        simp only [h, ↓reduceIte]; exact continuous_const
  have hsum : HasSum (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • X ^ k))
      (f (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • X ^ k)) := (gl_exp_summable X).hasSum.map f hcont
  rw [gl_exp_eq_tsum, gl_exp_eq_tsum]
  have hfun : (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • X ^ k)) =
      (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (gl_leftHom X) ^ k) := by
    funext k
    rw [hpow k]
    ext u v
    by_cases h : u.2 = v.2 <;> simp [f, gl_leftHom, h]
  rw [hfun] at hsum
  exact hsum.tsum_eq

lemma gl_exp_rightHom (X : Matrix (Fin 9) (Fin 9) ℝ) :
    NormedSpace.exp (gl_rightHom X) = gl_rightHom (NormedSpace.exp X) := by
  have hpow : ∀ k : ℕ, (gl_rightHom X) ^ k = gl_rightHom (X ^ k) := by
    intro k
    induction k with
    | zero =>
      ext u v; simp [gl_rightHom, Matrix.one_apply, Prod.ext_iff]
      by_cases h : u.1 = v.1 <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp only [Matrix.mul_apply, gl_rightHom, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      by_cases h1 : u.1 = v.1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases ha : u.1 = a
        · subst ha; simp [h1]
        · simp [ha]
  let f : Matrix (Fin 9) (Fin 9) ℝ →+ Matrix (Fin 9 × Fin 9) (Fin 9 × Fin 9) ℝ :=
    { toFun := gl_rightHom
      map_zero' := by ext u v; simp [gl_rightHom]
      map_add' := by intro A B; ext u v; by_cases h : u.1 = v.1 <;> simp [gl_rightHom, h] }
  have hcont : Continuous f :=
    continuous_pi fun u => continuous_pi fun v => by
      by_cases h : u.1 = v.1
      · change Continuous (fun X : Matrix (Fin 9) (Fin 9) ℝ => if u.1 = v.1 then X u.2 v.2 else 0)
        simp only [h, ↓reduceIte]; fun_prop
      · change Continuous (fun X : Matrix (Fin 9) (Fin 9) ℝ => if u.1 = v.1 then X u.2 v.2 else 0)
        simp only [h, ↓reduceIte]; exact continuous_const
  have hsum : HasSum (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • X ^ k))
      (f (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • X ^ k)) := (gl_exp_summable X).hasSum.map f hcont
  rw [gl_exp_eq_tsum, gl_exp_eq_tsum]
  have hfun : (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • X ^ k)) =
      (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (gl_rightHom X) ^ k) := by
    funext k
    rw [hpow k]
    ext u v
    by_cases h : u.1 = v.1 <;> simp [f, gl_rightHom, h]
  rw [hfun] at hsum
  exact hsum.tsum_eq

lemma gl_exp_MR_diag (t : ℝ) (h j : Fin 9) :
    NormedSpace.exp (t • gl_MR) (h, h) (j, j) = (NormedSpace.exp (t • gl_BR) h j) ^ 2 := by
  have hsplit : t • gl_MR = gl_leftHom (t • gl_BR) + gl_rightHom (t • gl_BR) := by
    ext u v
    simp only [gl_MR, gl_M, gl_BR, gl_leftHom, gl_rightHom, Matrix.smul_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.of_apply, smul_eq_mul, Int.cast_add]
    by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;> simp [h1, h2]; ring
  have hcomm : gl_leftHom (t • gl_BR) * gl_rightHom (t • gl_BR) =
      gl_rightHom (t • gl_BR) * gl_leftHom (t • gl_BR) := by
    ext u v
    simp only [Matrix.mul_apply, gl_leftHom, gl_rightHom, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [mul_comm]
  rw [hsplit, gl_exp_add_comm _ _ hcomm, gl_exp_leftHom, gl_exp_rightHom]
  simp only [Matrix.mul_apply, gl_leftHom, gl_rightHom, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp [sq]

-- Singleton vertices in W for j : Fin 3
def gl_diagV (j : Fin 3) : Fin 9 × Fin 9 := (⟨j.1, by omega⟩, ⟨j.1, by omega⟩)

lemma gl_s_diagV (j : Fin 3) : gl_s (gl_diagV j) = 1 := by
  unfold gl_s gl_isDiag gl_diagV
  simp [j.2]

def gl_pW (j : Fin 3) : gl_W :=
  ⟨gl_diagV j, ⟨0, by rw [gl_s_diagV]; omega⟩⟩

lemma gl_exp_AY_diag (t : ℝ) (h j : Fin 3) :
    NormedSpace.exp (t • gl_AY) (gl_pW h) (gl_pW j) =
      (gl_F ((gl_D : ℝ) * ((gl_r : ℝ) * t) - ((h.1 : ℝ) - (j.1 : ℝ)) * gl_alpha)) ^ 2 := by
  have hinter : (t • gl_AY) * gl_Q = gl_Q * (((gl_r : ℝ) * t) • gl_MR) := by
    rw [Matrix.smul_mul, gl_AY_intertwine, Matrix.mul_smul, smul_smul, mul_comm (gl_r : ℝ) t,
      Matrix.mul_smul]
  have hexp := gl_exp_intertwine (t • gl_AY) (((gl_r : ℝ) * t) • gl_MR) gl_Q hinter
  have hentry := congr_fun (congr_fun hexp (gl_pW h)) (gl_diagV j)
  have hlhs : (NormedSpace.exp (t • gl_AY) * gl_Q) (gl_pW h) (gl_diagV j) =
      NormedSpace.exp (t • gl_AY) (gl_pW h) (gl_pW j) := by
    simp only [Matrix.mul_apply, gl_Q, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    have h1 : ∀ u : Fin 9 × Fin 9,
        (∑ k : Fin ((gl_s u) ^ 2), NormedSpace.exp (t • gl_AY) (gl_pW h) ⟨u, k⟩ *
          (if u = gl_diagV j then (gl_s (gl_diagV j) : ℝ)⁻¹ else 0)) =
        if u = gl_diagV j then
          ∑ k : Fin ((gl_s u) ^ 2), NormedSpace.exp (t • gl_AY) (gl_pW h) ⟨u, k⟩
        else 0 := by
      intro u
      by_cases hu : u = gl_diagV j
      · subst hu; simp [gl_s_diagV]
      · simp [hu]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have huniq : ∀ k : Fin ((gl_s (gl_diagV j)) ^ 2), k = ⟨0, by rw [gl_s_diagV]; omega⟩ := by
      intro k; ext
      have hlt : k.1 < 1 := by simpa [gl_s_diagV] using k.2
      change k.1 = 0
      omega
    rw [Finset.sum_eq_single ⟨0, by rw [gl_s_diagV]; omega⟩]
    · rfl
    · intro k _ hk; exfalso; exact hk (huniq k)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrhs : (gl_Q * NormedSpace.exp (((gl_r : ℝ) * t) • gl_MR)) (gl_pW h) (gl_diagV j) =
      NormedSpace.exp (((gl_r : ℝ) * t) • gl_MR) (gl_diagV h) (gl_diagV j) := by
    simp [Matrix.mul_apply, gl_Q, gl_pW, gl_s_diagV]
  rw [hlhs, hrhs] at hentry
  rw [hentry, gl_diagV, gl_diagV, gl_exp_MR_diag, gl_exp_BR_entry]

-- Part 7: Transfer to Fin N and prove wishpool_target_prop

theorem wishpool_solution : wishpool_target_prop := by
  let N : ℕ := Fintype.card gl_W
  let e : gl_W ≃ Fin N := Fintype.equivFin gl_W
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => gl_AY (e.symm i) (e.symm j)
  let p : Fin 3 → Fin N := fun j => e (gl_pW j)
  let C : Finset (Fin N) := Finset.univ.image p
  refine ⟨N, A, C, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a; exact gl_AY_oriented.1 (e.symm a)
    · intro a b; exact gl_AY_oriented.2.1 (e.symm a) (e.symm b)
    · intro a b; exact gl_AY_oriented.2.2 (e.symm a) (e.symm b)
  · have hp_inj : Function.Injective p := by
      intro i j hij
      have h1 : gl_pW i = gl_pW j := e.injective hij
      have h2 : gl_diagV i = gl_diagV j := congr_arg Sigma.fst h1
      have h3 : (gl_diagV i).1.1 = (gl_diagV j).1.1 := congr_arg (fun z => z.1.1) h2
      exact Fin.ext h3
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  · let Pe : Matrix (Fin N) gl_W ℝ := Matrix.of fun i w => if e w = i then 1 else 0
    have hPe_inter : ∀ t : ℝ, (t • A) * Pe = Pe * (t • gl_AY) := by
      intro t
      ext i w
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, Pe, Matrix.of_apply]
      have hlhs : ∑ x : Fin N, (t * gl_AY (e.symm i) (e.symm x)) * (if e w = x then 1 else 0) =
          t * gl_AY (e.symm i) w := by
        rw [Finset.sum_eq_single (e w)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hrhs : ∑ x : gl_W, (if e x = i then 1 else 0) * (t * gl_AY x w) =
          t * gl_AY (e.symm i) w := by
        rw [Finset.sum_eq_single (e.symm i)]
        · simp
        · intro x _ hx
          have : e x ≠ i := fun h => hx (by rw [← h, e.symm_apply_apply])
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hlhs, hrhs]
    have hexp_A_entry : ∀ (t : ℝ) (h j : Fin 3),
        NormedSpace.exp (t • A) (p h) (p j) =
          (gl_F ((gl_D : ℝ) * ((gl_r : ℝ) * t) - ((h.1 : ℝ) - (j.1 : ℝ)) * gl_alpha)) ^ 2 := by
      intro t h j
      have hexp := gl_exp_intertwine (t • A) (t • gl_AY) Pe (hPe_inter t)
      have hentry := congr_fun (congr_fun hexp (p h)) (gl_pW j)
      have hlhs : (NormedSpace.exp (t • A) * Pe) (p h) (gl_pW j) =
          NormedSpace.exp (t • A) (p h) (p j) := by
        simp only [Matrix.mul_apply, Pe, Matrix.of_apply]
        rw [Finset.sum_eq_single (p j)]
        · simp [p]
        · intro x _ hx; simp [p, Ne.symm hx]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hrhs : (Pe * NormedSpace.exp (t • gl_AY)) (p h) (gl_pW j) =
          NormedSpace.exp (t • gl_AY) (gl_pW h) (gl_pW j) := by
        simp only [Matrix.mul_apply, Pe, Matrix.of_apply]
        rw [Finset.sum_eq_single (gl_pW h)]
        · simp [p]
        · intro x _ hx
          have : e x ≠ p h := fun hh => hx (e.injective hh)
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hlhs, hrhs] at hentry
      rw [hentry, gl_exp_AY_diag]
    have hA_skew : A.transpose = -A := by
      ext i j
      simp only [A, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      exact gl_AY_oriented.2.1 (e.symm i) (e.symm j)
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨h, _, rfl⟩
    have hjh : j ≠ h := fun hh => hab (by rw [hh])
    have hD_ne : (gl_D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt gl_D_pos)
    have hr_ne : (gl_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt gl_r_pos)
    let t0 : ℝ := ((h.1 : ℝ) - (j.1 : ℝ)) * gl_alpha / ((gl_D : ℝ) * (gl_r : ℝ))
    have ht0_entry : NormedSpace.exp (t0 • A) (p h) (p j) = 1 := by
      rw [hexp_A_entry]
      have harg : (gl_D : ℝ) * ((gl_r : ℝ) * t0) - ((h.1 : ℝ) - (j.1 : ℝ)) * gl_alpha = 0 := by
        dsimp [t0]; field_simp [hD_ne, hr_ne]; ring
      rw [harg]
      unfold gl_F
      norm_num
    constructor
    · refine ⟨t0, ?_⟩
      rw [ht0_entry, norm_one]
    · rintro ⟨σ, s, hσ, hs, hcomm⟩
      let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun x y => if x = σ y then s y else 0
      have hs_sq : ∀ x, s x * s x = 1 := by
        intro x; rcases hs x with h1 | h1 <;> rw [h1] <;> norm_num
      have hP_comm : A * P = P * A := by
        ext x y
        simp only [Matrix.mul_apply, P, Matrix.of_apply]
        have hlhs : ∑ z : Fin N, A x z * (if z = σ y then s y else 0) = A x (σ y) * s y := by
          simp
        have hrhs : ∑ z : Fin N, (if x = σ z then s z else 0) * A z y =
            s (σ.symm x) * A (σ.symm x) y := by
          rw [Finset.sum_eq_single (σ.symm x)]
          · simp
          · intro z _ hz
            have : x ≠ σ z := fun hh => hz (by rw [hh, σ.symm_apply_apply])
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hlhs, hrhs]
        have hc := hcomm (σ.symm x) y
        rw [σ.apply_symm_apply] at hc
        rw [hc]
        have hsy := hs_sq y
        calc
          s (σ.symm x) * s y * A (σ.symm x) y * s y
              = s (σ.symm x) * (s y * s y) * A (σ.symm x) y := by ring
          _ = s (σ.symm x) * A (σ.symm x) y := by rw [hsy, mul_one]
      have hP_exp : ∀ t : ℝ, NormedSpace.exp (t • A) * P = P * NormedSpace.exp (t • A) := by
        intro t
        apply gl_exp_intertwine
        rw [Matrix.smul_mul, Matrix.mul_smul, hP_comm]
      let e_vec : Fin N → (Fin N → ℝ) := fun u x => if x = u then 1 else 0
      have hexp_t0_col : (NormedSpace.exp (t0 • A)).mulVec (e_vec (p j)) = e_vec (p h) := by
        ext x
        have hcol := gl_exp_col_eq_basis (t0 • A) (by rw [Matrix.transpose_smul, hA_skew, smul_neg])
          (p j) (p h) ht0_entry x
        simpa [e_vec, Matrix.mulVec, dotProduct] using hcol
      have hP_col : ∀ u : Fin N, P.mulVec (e_vec u) = s u • e_vec (σ u) := by
        intro u; ext x
        simp [P, e_vec, Matrix.mulVec, dotProduct]
      have hstep : (NormedSpace.exp (t0 • A)).mulVec (e_vec (p j)) =
          s (p j) • P.mulVec (e_vec (p j)) := by
        rw [hexp_t0_col, hP_col, hσ, smul_smul, hs_sq, one_smul]
      have hind : ∀ k : ℕ,
          (NormedSpace.exp (((k : ℝ) * t0) • A)).mulVec (e_vec (p j)) =
            (s (p j)) ^ k • (P ^ k).mulVec (e_vec (p j)) := by
        intro k
        induction k with
        | zero => simp [NormedSpace.exp_zero]
        | succ k ih =>
          have hadd : (((k + 1 : ℕ) : ℝ) * t0) • A = (((k : ℝ) * t0) • A) + (t0 • A) := by
            push_cast; rw [add_mul, one_mul, add_smul]
          have hcm : (((k : ℝ) * t0) • A) * (t0 • A) = (t0 • A) * (((k : ℝ) * t0) • A) := by
            simp [smul_smul, mul_comm]
          rw [hadd, gl_exp_add_comm _ _ hcm, ← Matrix.mulVec_mulVec, hstep,
            Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP_exp, ← Matrix.mulVec_mulVec,
            ih, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ' (s (p j)) k, ← pow_succ' P k]
      have hP_pow : ∀ (k : ℕ) (u : Fin N), ∃ c : ℝ, c ^ 2 = 1 ∧
          (P ^ k).mulVec (e_vec u) = c • e_vec ((σ ^ k) u) := by
        intro k
        induction k with
        | zero => intro u; exact ⟨1, by norm_num, by simp⟩
        | succ k ih =>
          intro u
          rcases ih u with ⟨c, hc, hce⟩
          refine ⟨c * s ((σ ^ k) u), ?_, ?_⟩
          · have hs2 := hs_sq ((σ ^ k) u)
            nlinarith
          · rw [pow_succ', ← Matrix.mulVec_mulVec, hce, Matrix.mulVec_smul, hP_col,
              smul_smul, pow_succ', Equiv.Perm.mul_apply]
      let m : ℕ := orderOf σ
      have hm_pos : 0 < m := orderOf_pos σ
      have hσm : σ ^ m = 1 := pow_orderOf_eq_one σ
      rcases hP_pow m (p j) with ⟨c, hc, hPm⟩
      rw [hσm, Equiv.Perm.one_apply] at hPm
      have hdiag_val := congr_fun (hind m) (p j)
      rw [hPm, smul_smul] at hdiag_val
      have hlhs_d : ((NormedSpace.exp (((m : ℝ) * t0) • A)).mulVec (e_vec (p j))) (p j) =
          NormedSpace.exp (((m : ℝ) * t0) • A) (p j) (p j) := by
        simp [e_vec, Matrix.mulVec, dotProduct]
      have hrhs_d : (((s (p j)) ^ m * c) • e_vec (p j)) (p j) = (s (p j)) ^ m * c := by
        simp [e_vec]
      rw [hlhs_d, hrhs_d] at hdiag_val
      have hs_pow_sq : ((s (p j)) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        have : (s (p j)) ^ 2 = 1 := by rw [sq]; exact hs_sq (p j)
        rw [this, one_pow]
      have hval_sq : (NormedSpace.exp (((m : ℝ) * t0) • A) (p j) (p j)) ^ 2 = 1 := by
        rw [hdiag_val, mul_pow, hs_pow_sq, hc, one_mul]
      rw [hexp_A_entry] at hval_sq
      have harg_m : (gl_D : ℝ) * ((gl_r : ℝ) * ((m : ℝ) * t0)) -
          ((j.1 : ℝ) - (j.1 : ℝ)) * gl_alpha =
          ((m : ℝ) * ((h.1 : ℝ) - (j.1 : ℝ))) * gl_alpha := by
        dsimp [t0]; field_simp [hD_ne, hr_ne]; ring
      rw [harg_m] at hval_sq
      have hF_sq : (gl_F (((m : ℝ) * ((h.1 : ℝ) - (j.1 : ℝ))) * gl_alpha)) ^ 2 = 1 := by
        have hnonneg : 0 ≤ (gl_F (((m : ℝ) * ((h.1 : ℝ) - (j.1 : ℝ))) * gl_alpha)) ^ 2 :=
          sq_nonneg _
        nlinarith
      have hsin0 := gl_F_sq_eq_one_imp_sin_zero _ hF_sq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjh) with hlt | hgt
      · let K : ℕ := m * (h.1 - j.1)
        have hK_pos : 0 < K := Nat.mul_pos hm_pos (Nat.sub_pos_of_lt hlt)
        have hK_eq : ((K : ℝ) * gl_alpha) = ((m : ℝ) * ((h.1 : ℝ) - (j.1 : ℝ))) * gl_alpha := by
          dsimp [K]
          rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt)]
        rw [← hK_eq] at hsin0
        exact gl_sin_nat_mul_alpha_ne_zero K hK_pos hsin0
      · let K : ℕ := m * (j.1 - h.1)
        have hK_pos : 0 < K := Nat.mul_pos hm_pos (Nat.sub_pos_of_lt hgt)
        have hK_eq : -((K : ℝ) * gl_alpha) = ((m : ℝ) * ((h.1 : ℝ) - (j.1 : ℝ))) * gl_alpha := by
          dsimp [K]
          rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hgt)]
          ring
        rw [← hK_eq, Real.sin_neg, neg_eq_zero] at hsin0
        exact gl_sin_nat_mul_alpha_ne_zero K hK_pos hsin0
