import Target

open MvPolynomial
open scoped BigOperators

private def falling {K : Type} [Field K] (n r : ℕ) : K :=
  ∏ j ∈ Finset.range r, ((n : K) - (j : K))

private theorem falling_zero_of_lt {K : Type} [Field K] {n r : ℕ} (h : n < r) :
    falling (K := K) n r = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (n : K))

private theorem derivativePowerMonomial {K : Type} [Field K] {d : ℕ}
    (i : Fin d) (r : ℕ) (n : Fin d →₀ ℕ) (a : K) :
    ((pderiv i).toLinearMap ^ r) (monomial n a) =
      monomial (n - Finsupp.single i r) (a * falling (n i) r) := by
  induction r with
  | zero => simp [falling, Module.End.one_apply]
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Derivation.coeFn_coe, pderiv_monomial]
    rw [tsub_tsub, ← Finsupp.single_add]
    congr 1
    have next : falling (K := K) (n i) (r + 1) =
        falling (n i) r * ((n i : K) - (r : K)) := Finset.prod_range_succ _ _
    rw [next]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, ← mul_assoc]
    by_cases h : r ≤ n i
    · rw [Nat.cast_sub h]
    · have hzero := falling_zero_of_lt (K := K) (Nat.lt_of_not_ge h)
      change a * falling (n i) r * ((n i - r : ℕ) : K) =
        a * falling (n i) r * ((n i : K) - (r : K))
      simp [hzero]

private noncomputable def derivativeOrders {d : ℕ} (indices : List (Fin d)) (orders : Fin d →₀ ℕ) :
    Fin d →₀ ℕ :=
  (indices.map fun i => Finsupp.single i (orders i)).sum

private theorem derivativeOrders_zero {d : ℕ} {indices : List (Fin d)}
    (orders : Fin d →₀ ℕ) {i : Fin d} (hi : i ∉ indices) :
    derivativeOrders indices orders i = 0 := by
  induction indices with
  | nil => simp [derivativeOrders]
  | cons j indices ih =>
    have hne : i ≠ j := fun e => hi (by simp [e])
    have htail : i ∉ indices := fun h => hi (List.mem_cons_of_mem _ h)
    simp [derivativeOrders, Finsupp.single_eq_of_ne hne,
      show (indices.map fun j => Finsupp.single j (orders j)).sum i = 0 from ih htail]

private theorem derivativeListMonomial {K : Type} [Field K] {d : ℕ}
    (orders : Fin d →₀ ℕ) (indices : List (Fin d)) (hn : indices.Nodup)
    (n : Fin d →₀ ℕ) (a : K) :
    ((indices.map fun i => (pderiv i).toLinearMap ^ orders i).prod) (monomial n a) =
      monomial (n - derivativeOrders indices orders)
        (a * (indices.map fun i => falling (n i) (orders i)).prod) := by
  induction indices with
  | nil => simp [derivativeOrders, Module.End.one_apply]
  | cons i indices ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih ht, derivativePowerMonomial, tsub_tsub]
    have hindex : (n - derivativeOrders indices orders) i = n i := by
      rw [Finsupp.tsub_apply, derivativeOrders_zero orders hi, tsub_zero]
    rw [hindex]
    simp only [derivativeOrders, List.map_cons, List.sum_cons, List.prod_cons,
      add_comm (List.sum _)]
    congr 1
    ring

private theorem derivativeOrders_finRange {d : ℕ} (orders : Fin d →₀ ℕ) :
    derivativeOrders (List.finRange d) orders = orders := by
  rw [derivativeOrders, ← List.sum_toFinset _ (List.nodup_finRange d), List.toFinset_finRange]
  rw [← Finsupp.sum_fintype orders (fun i c => Finsupp.single i c) (fun _ => Finsupp.single_zero _)]
  exact Finsupp.sum_single orders

private def multiFalling {K : Type} [Field K] {d : ℕ} (n orders : Fin d →₀ ℕ) : K :=
  ∏ i, falling (n i) (orders i)

private theorem partialMonomial {K : Type} [Field K] {d : ℕ}
    (orders n : Fin d →₀ ℕ) (a : K) :
    keninsKiselevPartial orders (monomial n a) = monomial (n - orders) (a * multiFalling n orders) := by
  rw [keninsKiselevPartial, derivativeListMonomial orders _ (List.nodup_finRange d),
    derivativeOrders_finRange, ← List.prod_toFinset _ (List.nodup_finRange d), List.toFinset_finRange]
  rfl

private theorem scaledPartialMonomial {K : Type} [Field K] {d : ℕ}
    (orders n : Fin d →₀ ℕ) :
    monomial orders (1 : K) * keninsKiselevPartial orders (monomial n 1) =
      monomial n (multiFalling n orders) := by
  rw [partialMonomial, monomial_mul_monomial, one_mul, one_mul]
  by_cases h : orders ≤ n
  · rw [add_comm orders, tsub_add_cancel_of_le h]
  · have hex : ∃ i, n i < orders i := by
      by_contra! bound
      exact h bound
    obtain ⟨i, hi⟩ := hex
    have hz : multiFalling (K := K) n orders = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (falling_zero_of_lt hi)
    simp [hz]

private theorem multiFalling_increment {K : Type} [Field K] {d : ℕ}
    (n orders : Fin d →₀ ℕ) (i : Fin d) :
    multiFalling (K := K) n (orders + Finsupp.single i 1) =
      ((n i : K) - (orders i : K)) * multiFalling n orders := by
  unfold multiFalling
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => falling (n j) (orders j)) (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, falling (K := K) (n j)
      ((orders + Finsupp.single i 1 : Fin d →₀ ℕ) j)) =
      ∏ j ∈ Finset.univ.erase i, falling (K := K) (n j) (orders j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  have next : falling (K := K) (n i) (orders i + 1) =
      falling (n i) (orders i) * ((n i : K) - (orders i : K)) := Finset.prod_range_succ _ _
  rw [next]
  ring

private theorem sum_multiFalling_increment {K : Type} [Field K] {d : ℕ}
    (n orders : Fin d →₀ ℕ) :
    (∑ i : Fin d, multiFalling (K := K) n (orders + Finsupp.single i 1)) =
      ((n.degree : K) - (orders.degree : K)) * multiFalling n orders := by
  simp_rw [multiFalling_increment, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finsupp.degree_eq_sum, Nat.cast_sum]

private noncomputable def shiftedEulerTerms (K : Type) [Field K] (d : ℕ) :
    ℕ → List ((Fin d →₀ ℕ) × K)
  | 0 => [(0, 1)]
  | r + 1 => (shiftedEulerTerms K d r).flatMap fun (orders, c) =>
      (orders, c * ((orders.degree : K) - ((r + 1 : ℕ) : K))) ::
        (List.finRange d).map (fun j => (orders + Finsupp.single j 1, c))

private def scalarTerms {K : Type} [Field K] {d : ℕ}
    (n : Fin d →₀ ℕ) (terms : List ((Fin d →₀ ℕ) × K)) : K :=
  (terms.map fun (orders, c) => c * multiFalling n orders).sum

private theorem scalarTerms_step {K : Type} [Field K] {d : ℕ} (r : ℕ)
    (n : Fin d →₀ ℕ) (terms : List ((Fin d →₀ ℕ) × K)) :
    scalarTerms n (terms.flatMap fun (orders, c) =>
      (orders, c * ((orders.degree : K) - ((r + 1 : ℕ) : K))) ::
        (List.finRange d).map (fun j => (orders + Finsupp.single j 1, c))) =
      scalarTerms n terms * ((n.degree : K) - ((r + 1 : ℕ) : K)) := by
  induction terms with
  | nil => simp [scalarTerms]
  | cons a terms ih =>
    obtain ⟨orders, c⟩ := a
    simp only [List.flatMap_cons, scalarTerms, List.map_append, List.sum_append, List.map_cons,
      List.map_map, List.sum_cons] at ih ⊢
    rw [ih]
    rw [← List.sum_toFinset _ (List.nodup_finRange d), List.toFinset_finRange]
    simp only [Function.comp_def]
    rw [← Finset.mul_sum, sum_multiFalling_increment]
    ring

private theorem shiftedEulerScalar {K : Type} [Field K] {d : ℕ}
    (r : ℕ) (n : Fin d →₀ ℕ) :
    scalarTerms n (shiftedEulerTerms K d r) =
      ∏ j ∈ Finset.range r, ((n.degree : K) - ((j + 1 : ℕ) : K)) := by
  induction r with
  | zero => simp [shiftedEulerTerms, scalarTerms, multiFalling, falling]
  | succ r ih => rw [shiftedEulerTerms, scalarTerms_step, ih, Finset.prod_range_succ]

private theorem multiFalling_single {K : Type} [Field K] {d : ℕ}
    (n : Fin d →₀ ℕ) (i : Fin d) (r : ℕ) :
    multiFalling (K := K) n (Finsupp.single i r) = falling (n i) r := by
  unfold multiFalling
  rw [Finset.prod_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hne
    simp [Finsupp.single_eq_of_ne hne, falling]
  · simp

private noncomputable def rawTerms {K : Type} [Field K] {d : ℕ} (i : Fin d) (r : ℕ)
    (terms : List ((Fin d →₀ ℕ) × K)) : List (KeninsKiselevBidifferentialTerm K d) :=
  terms.map fun (orders, c) => ⟨orders, Finsupp.single i r, C c * monomial orders 1⟩

private theorem apply_append {K : Type} [Field K] {d : ℕ}
    (ts us : List (KeninsKiselevBidifferentialTerm K d)) (p q : MvPolynomial (Fin d) K) :
    keninsKiselevApply (ts ++ us) p q = keninsKiselevApply ts p q + keninsKiselevApply us p q := by
  simp only [keninsKiselevApply, List.map_append, List.sum_append]

private noncomputable def reverseTerms {K : Type} [Field K] {d : ℕ}
    (ts : List (KeninsKiselevBidifferentialTerm K d)) : List (KeninsKiselevBidifferentialTerm K d) :=
  ts.map fun t => ⟨t.rightOrder, t.leftOrder, -t.coefficient⟩

private theorem apply_reverse {K : Type} [Field K] {d : ℕ}
    (ts : List (KeninsKiselevBidifferentialTerm K d)) (p q : MvPolynomial (Fin d) K) :
    keninsKiselevApply (reverseTerms ts) p q = -keninsKiselevApply ts q p := by
  induction ts with
  | nil => simp [keninsKiselevApply, reverseTerms]
  | cons t ts ih =>
    simp only [reverseTerms, keninsKiselevApply, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem rawTermMonomial {K : Type} [Field K] {d : ℕ}
    (i : Fin d) (r : ℕ) (n m orders : Fin d →₀ ℕ) (c : K) :
    X i ^ r * (C c * monomial orders 1 * keninsKiselevPartial orders (monomial n 1) *
      keninsKiselevPartial (Finsupp.single i r) (monomial m 1)) =
      monomial (n + m) (c * multiFalling n orders * falling (m i) r) := by
  calc
    _ = C c * ((monomial orders 1 * keninsKiselevPartial orders (monomial n 1)) *
        (X i ^ r * keninsKiselevPartial (Finsupp.single i r) (monomial m 1))) := by ring
    _ = _ := by
      rw [scaledPartialMonomial, X_pow_eq_monomial, scaledPartialMonomial,
        multiFalling_single, monomial_mul_monomial, C_mul_monomial]
      congr 1
      ring

private theorem rawTermsMonomial {K : Type} [Field K] {d : ℕ}
    (i : Fin d) (r : ℕ) (n m : Fin d →₀ ℕ) (terms : List ((Fin d →₀ ℕ) × K)) :
    X i ^ r * keninsKiselevApply (rawTerms i r terms) (monomial n 1) (monomial m 1) =
      monomial (n + m) (scalarTerms n terms * falling (m i) r) := by
  induction terms with
  | nil => simp [rawTerms, keninsKiselevApply, scalarTerms]
  | cons term terms ih =>
    obtain ⟨orders, c⟩ := term
    simp only [rawTerms, keninsKiselevApply, scalarTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, rawTermMonomial, add_mul, map_add]

private theorem operator_exists {K : Type} [Field K] {d : ℕ} (i : Fin d) (r : ℕ) :
    keninsKiselevHasOperator K i r := by
  let ts := rawTerms i r (shiftedEulerTerms K d r)
  refine ⟨ts ++ reverseTerms ts, ?_, ?_⟩
  · intro p q
    simp only [apply_append, apply_reverse]
    ring
  · intro n m
    simp only [apply_append, apply_reverse, ← sub_eq_add_neg, mul_sub, ts, rawTermsMonomial,
      shiftedEulerScalar, keninsKiselevCoefficient, falling]
    rw [add_comm m n, ← map_sub, C_mul_monomial, mul_one]

theorem wishpool_solution : wishpool_target_prop := by
  constructor <;> exact ⟨fun _ => operator_exists 0 1, operator_exists 0 2,
    fun r _ => operator_exists 0 r⟩
