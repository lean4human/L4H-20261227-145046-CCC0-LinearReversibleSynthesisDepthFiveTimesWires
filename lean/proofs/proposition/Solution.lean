import Target

/-!
 Linear Reversible Synthesis on a Line in Depth 5n

Constructive proof of Kutin–Moulton–Smithline (2007), Theorem 7.1:
every invertible binary n x n matrix can be synthesized on a linear
nearest-neighbor architecture in CNOT depth at most 5n, using:
1. A depth-n odd-even transposition sorting network.
2. A depth-2n clearing network reducing U to northwest-triangular form.
3. A depth-3n reversal network reducing northwest-triangular form to 1.
-/

private def layerMat {n : ℕ} (layer : List (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  (layer.map (fun p => lineClassical p.1 p.2)).prod

private def ValidLayer {n : ℕ} (layer : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ layer, lineAdjacent p.1 p.2) ∧ layer.Pairwise lineDisjoint

private lemma lineAdjacent_ne {n : ℕ} {a b : Fin n} (h : lineAdjacent a b) : a ≠ b := by
  intro heq
  subst heq
  rcases h with h | h <;> omega

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma lineClassical_mul_apply {n : ℕ} {c t : Fin n} (_h : c ≠ t)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (r k : Fin n) :
    (lineClassical c t * M) r k = if r = t then M t k + M c k else M r k := by
  rw [lineClassical, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  have hsum : (∑ x : Fin n, Matrix.single t c (1 : ZMod 2) r x * M x k) =
      if r = t then M c k else 0 := by
    by_cases hr : r = t
    · subst hr
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_single c]
      · simp [Matrix.single]
      · intro b _ hb
        simp [Matrix.single, hb.symm]
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
      apply Finset.sum_eq_zero
      intro b _
      simp [Matrix.single, Ne.symm hr]
  rw [hsum]
  by_cases hr : r = t
  · subst hr; simp
  · simp [hr]

private lemma lineClassical_sq {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    lineClassical c t * lineClassical c t = 1 := by
  ext r k
  rw [lineClassical_mul_apply h]
  have h1 : ∀ a b : Fin n, lineClassical c t a b =
      (if a = b then 1 else 0) + (if a = t ∧ b = c then 1 else 0) := by
    intro a b
    simp [lineClassical, Matrix.one_apply, Matrix.single, eq_comm]
  by_cases hr : r = t
  · subst hr
    simp only [↓reduceIte, h1 r k, h1 c k, Matrix.one_apply]
    by_cases htk : r = k
    · subst htk; simp [h, h.symm]
    · by_cases hck : c = k
      · subst hck; simp [htk, h, zmod2_add_self]
      · simp [htk, hck, Ne.symm hck, h]
  · simp only [hr, ↓reduceIte, h1 r k, Matrix.one_apply]
    simp

private lemma lineClassical_comm {n : ℕ} {g h : Fin n × Fin n} (hd : lineDisjoint g h) :
    lineClassical g.1 g.2 * lineClassical h.1 h.2 =
      lineClassical h.1 h.2 * lineClassical g.1 g.2 := by
  rcases hd with ⟨_, h12, h21, _⟩
  ext r k
  simp only [lineClassical, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply]
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single g.2 g.1 1
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single h.2 h.1 1
  have hgh : (A * B) r k = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = g.1
    · subst hx; simp [A, B, Matrix.single, h12.symm]
    · simp [A, Matrix.single, Ne.symm hx]
  have hhg : (B * A) r k = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = h.1
    · subst hx; simp [A, B, Matrix.single, h21]
    · simp [B, Matrix.single, Ne.symm hx]
  change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r k + A r k + (B r k + (A * B) r k) =
    (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r k + B r k + (A r k + (B * A) r k)
  rw [hgh, hhg]
  ring

private lemma lineClassical_comm_layerMat {n : ℕ} {g : Fin n × Fin n} {L : List (Fin n × Fin n)}
    (hd : ∀ h ∈ L, lineDisjoint g h) :
    lineClassical g.1 g.2 * layerMat L = layerMat L * lineClassical g.1 g.2 := by
  induction L with
  | nil => simp [layerMat]
  | cons h t ih =>
    simp only [layerMat, List.map_cons, List.prod_cons]
    have h1 := lineClassical_comm (hd h (by simp))
    have h2 := ih (fun x hx => hd x (by simp [hx]))
    calc lineClassical g.1 g.2 * (lineClassical h.1 h.2 * layerMat t)
        = (lineClassical g.1 g.2 * lineClassical h.1 h.2) * layerMat t := by rw [Matrix.mul_assoc]
      _ = (lineClassical h.1 h.2 * lineClassical g.1 g.2) * layerMat t := by rw [h1]
      _ = lineClassical h.1 h.2 * (lineClassical g.1 g.2 * layerMat t) := by rw [Matrix.mul_assoc]
      _ = lineClassical h.1 h.2 * (layerMat t * lineClassical g.1 g.2) := by rw [h2]
      _ = (lineClassical h.1 h.2 * layerMat t) * lineClassical g.1 g.2 := by rw [Matrix.mul_assoc]

private lemma layerMat_sq {n : ℕ} {L : List (Fin n × Fin n)} (hL : ValidLayer L) :
    layerMat L * layerMat L = 1 := by
  induction L with
  | nil => simp [layerMat]
  | cons g t ih =>
    rcases hL with ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    have hg_ne : g.1 ≠ g.2 := lineAdjacent_ne (hadj g (by simp))
    have ht_valid : ValidLayer t := ⟨fun p hp => hadj p (by simp [hp]), hpw.2⟩
    have hcomm := lineClassical_comm_layerMat hpw.1
    simp only [layerMat, List.map_cons, List.prod_cons]
    calc (lineClassical g.1 g.2 * layerMat t) * (lineClassical g.1 g.2 * layerMat t)
        = lineClassical g.1 g.2 * ((layerMat t * lineClassical g.1 g.2) * layerMat t) := by
          simp only [Matrix.mul_assoc]
      _ = lineClassical g.1 g.2 * ((lineClassical g.1 g.2 * layerMat t) * layerMat t) := by
          rw [← hcomm]
      _ = (lineClassical g.1 g.2 * lineClassical g.1 g.2) * (layerMat t * layerMat t) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [lineClassical_sq hg_ne, ih ht_valid]
      _ = 1 := Matrix.one_mul 1

private lemma layerMat_det_ne_zero {n : ℕ} {L : List (Fin n × Fin n)} (hL : ValidLayer L) :
    (layerMat L).det ≠ 0 := by
  intro h0
  have h1 : (layerMat L * layerMat L).det = 1 := by rw [layerMat_sq hL, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma foldl_reverse_eq {n : ℕ} (layers : List (List (Fin n × Fin n)))
    (hvalid : ∀ L ∈ layers, ValidLayer L)
    (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (hfold : layers.foldl (fun cur L => layerMat L * cur) U = 1) :
    layers.reverse.foldl (fun cur L => layerMat L * cur) 1 = U := by
  induction layers generalizing U with
  | nil => simpa using hfold.symm
  | cons L Ls ih =>
    simp only [List.foldl_cons] at hfold
    have hL : ValidLayer L := hvalid L (by simp)
    have hLs : ∀ X ∈ Ls, ValidLayer X := fun X hX => hvalid X (by simp [hX])
    have hrec := ih hLs (layerMat L * U) hfold
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, hrec,
      ← Matrix.mul_assoc, layerMat_sq hL, Matrix.one_mul]

/-!  Odd-even gate layers -/

private def oeFilterMap (n t : ℕ) (f : (i : Fin n) → i.val + 1 < n → Option Bool) :
    List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun i =>
    if h : i.val % 2 = t % 2 ∧ i.val + 1 < n then
      match f i h.2 with
      | none => none
      | some true => some (i, ⟨i.val + 1, h.2⟩)
      | some false => some (⟨i.val + 1, h.2⟩, i)
    else none

private lemma validLayer_oeFilterMap (n t : ℕ)
    (f : (i : Fin n) → i.val + 1 < n → Option Bool) :
    ValidLayer (oeFilterMap n t f) := by
  constructor
  · intro p hp
    simp only [oeFilterMap, List.mem_filterMap] at hp
    rcases hp with ⟨i, _, hi⟩
    split_ifs at hi with h
    · cases hf : f i h.2 with
      | none => simp [hf] at hi
      | some b =>
        cases b <;> simp [hf] at hi <;> subst hi <;> simp [lineAdjacent]
  · unfold oeFilterMap
    have hpw : (List.finRange n).Pairwise (fun i j : Fin n => i.val < j.val) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp [hab]
    refine List.Pairwise.filterMap (f := fun i : Fin n =>
      if h : i.val % 2 = t % 2 ∧ i.val + 1 < n then
        match f i h.2 with
        | none => none
        | some true => some (i, ⟨i.val + 1, h.2⟩)
        | some false => some (⟨i.val + 1, h.2⟩, i)
      else none) ?_ hpw
    intro i j hij p hp q hq
    split_ifs at hp with hi
    · split_ifs at hq with hj
      · have hgap : i.val + 2 ≤ j.val := by omega
        have hp_pair : p = (i, ⟨i.val + 1, hi.2⟩) ∨ p = (⟨i.val + 1, hi.2⟩, i) := by
          cases hf : f i hi.2 with
          | none => simp [hf] at hp
          | some b => cases b <;> simp [hf] at hp <;> simp [← hp]
        have hq_pair : q = (j, ⟨j.val + 1, hj.2⟩) ∨ q = (⟨j.val + 1, hj.2⟩, j) := by
          cases hf : f j hj.2 with
          | none => simp [hf] at hq
          | some b => cases b <;> simp [hf] at hq <;> simp [← hq]
        rcases hp_pair with rfl | rfl <;> rcases hq_pair with rfl | rfl <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private lemma layerMat_mul_apply_of_not_target {n : ℕ} {L : List (Fin n × Fin n)}
    (hvalid : ValidLayer L) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (r k : Fin n)
    (hnt : ∀ p ∈ L, p.2 ≠ r) :
    (layerMat L * M) r k = M r k := by
  induction L with
  | nil => simp [layerMat]
  | cons g t ih =>
    rcases hvalid with ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    simp only [layerMat, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    have hg_ne : g.1 ≠ g.2 := lineAdjacent_ne (hadj g (by simp))
    rw [lineClassical_mul_apply hg_ne, ite_eq_right (Ne.symm (hnt g (by simp)))]
    exact ih ⟨fun p hp => hadj p (by simp [hp]), hpw.2⟩ (fun p hp => hnt p (by simp [hp]))

private lemma layerMat_mul_apply_of_mem {n : ℕ} {L : List (Fin n × Fin n)}
    (hvalid : ValidLayer L) (M : Matrix (Fin n) (Fin n) (ZMod 2)) {c t : Fin n}
    (hmem : (c, t) ∈ L) (k : Fin n) :
    (layerMat L * M) t k = M t k + M c k := by
  induction L with
  | nil => simp at hmem
  | cons g rest ih =>
    rcases hvalid with ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    have hg_ne : g.1 ≠ g.2 := lineAdjacent_ne (hadj g (by simp))
    have hrest_valid : ValidLayer rest := ⟨fun p hp => hadj p (by simp [hp]), hpw.2⟩
    simp only [layerMat, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [lineClassical_mul_apply hg_ne, ite_eq_left rfl]
      have hnt_t : ∀ p ∈ rest, p.2 ≠ t := fun p hp => (hpw.1 p hp).2.2.2.symm
      have hnt_c : ∀ p ∈ rest, p.2 ≠ c := fun p hp => (hpw.1 p hp).2.1.symm
      change (layerMat rest * M) t k + (layerMat rest * M) c k = M t k + M c k
      rw [layerMat_mul_apply_of_not_target hrest_valid M t k hnt_t,
          layerMat_mul_apply_of_not_target hrest_valid M c k hnt_c]
    · have hgt : g.2 ≠ t := (hpw.1 (c, t) hmem').2.2.2
      rw [lineClassical_mul_apply hg_ne, ite_eq_right (Ne.symm hgt)]
      exact ih hrest_valid hmem'

private lemma mem_oeFilterMap_iff (n t : ℕ)
    (f : (i : Fin n) → i.val + 1 < n → Option Bool) (p : Fin n × Fin n) :
    p ∈ oeFilterMap n t f ↔
      ∃ (i : Fin n) (h : i.val % 2 = t % 2 ∧ i.val + 1 < n),
        (f i h.2 = some true ∧ p = (i, ⟨i.val + 1, h.2⟩)) ∨
        (f i h.2 = some false ∧ p = (⟨i.val + 1, h.2⟩, i)) := by
  simp only [oeFilterMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    · cases hf : f i h.2 with
      | none => simp [hf] at hi
      | some b =>
        cases b
        · simp [hf] at hi; exact ⟨i, h, Or.inr ⟨hf, hi.symm⟩⟩
        · simp [hf] at hi; exact ⟨i, h, Or.inl ⟨hf, hi.symm⟩⟩
  · rintro ⟨i, h, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩
    · exact ⟨i, by simp [h, hf]⟩
    · exact ⟨i, by simp [h, hf]⟩

private lemma oeFilterMap_mul_pair {n t : ℕ}
    (f : (i : Fin n) → i.val + 1 < n → Option Bool)
    (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (k : Fin n) :
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    match f i hi with
    | none =>
      (layerMat (oeFilterMap n t f) * M) i k = M i k ∧
      (layerMat (oeFilterMap n t f) * M) ip1 k = M ip1 k
    | some true =>
      (layerMat (oeFilterMap n t f) * M) i k = M i k ∧
      (layerMat (oeFilterMap n t f) * M) ip1 k = M ip1 k + M i k
    | some false =>
      (layerMat (oeFilterMap n t f) * M) i k = M i k + M ip1 k ∧
      (layerMat (oeFilterMap n t f) * M) ip1 k = M ip1 k := by
  have hval := validLayer_oeFilterMap n t f
  let ip1 : Fin n := ⟨i.val + 1, hi⟩
  have hno_other_i : ∀ p ∈ oeFilterMap n t f, p.2 = i → p = (ip1, i) ∧ f i hi = some false := by
    intro p hp hpi
    rw [mem_oeFilterMap_iff] at hp
    rcases hp with ⟨j, hj, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩
    · exfalso; have : j.val + 1 = i.val := congrArg Fin.val hpi; omega
    · have hji : j = i := Fin.ext (congrArg Fin.val hpi)
      subst hji
      exact ⟨rfl, hf⟩
  have hno_other_ip1 : ∀ p ∈ oeFilterMap n t f, p.2 = ip1 → p = (i, ip1) ∧ f i hi = some true := by
    intro p hp hpi
    rw [mem_oeFilterMap_iff] at hp
    rcases hp with ⟨j, hj, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩
    · have hji : j = i := Fin.ext (by have := congrArg Fin.val hpi; dsimp [ip1] at this; omega)
      subst hji
      exact ⟨rfl, hf⟩
    · exfalso; have : j.val = i.val + 1 := congrArg Fin.val hpi; omega
  cases hf : f i hi with
  | none =>
    constructor
    · apply layerMat_mul_apply_of_not_target hval M i k
      intro p hp heq; have := (hno_other_i p hp heq).2; rw [hf] at this; cases this
    · apply layerMat_mul_apply_of_not_target hval M ip1 k
      intro p hp heq; have := (hno_other_ip1 p hp heq).2; rw [hf] at this; cases this
  | some b =>
    cases b
    · constructor
      · have hmem : (ip1, i) ∈ oeFilterMap n t f :=
          (mem_oeFilterMap_iff n t f (ip1, i)).mpr ⟨i, ⟨hpar, hi⟩, Or.inr ⟨hf, rfl⟩⟩
        exact layerMat_mul_apply_of_mem hval M hmem k
      · apply layerMat_mul_apply_of_not_target hval M ip1 k
        intro p hp heq; have := (hno_other_ip1 p hp heq).2; rw [hf] at this; cases this
    · constructor
      · apply layerMat_mul_apply_of_not_target hval M i k
        intro p hp heq; have := (hno_other_i p hp heq).2; rw [hf] at this; cases this
      · have hmem : (i, ip1) ∈ oeFilterMap n t f :=
          (mem_oeFilterMap_iff n t f (i, ip1)).mpr ⟨i, ⟨hpar, hi⟩, Or.inl ⟨hf, rfl⟩⟩
        exact layerMat_mul_apply_of_mem hval M hmem k

private lemma oeFilterMap_mul_unpaired {n t : ℕ}
    (f : (i : Fin n) → i.val + 1 < n → Option Bool)
    (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (r : Fin n)
    (h1 : ¬(r.val % 2 = t % 2 ∧ r.val + 1 < n))
    (h2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t % 2)) (k : Fin n) :
    (layerMat (oeFilterMap n t f) * M) r k = M r k := by
  apply layerMat_mul_apply_of_not_target (validLayer_oeFilterMap n t f) M r k
  intro p hp hpr
  rw [mem_oeFilterMap_iff] at hp
  rcases hp with ⟨i, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · have : i.val + 1 = r.val := congrArg Fin.val hpr
    exact h2 ⟨by omega, by omega⟩
  · have : i.val = r.val := congrArg Fin.val hpr
    exact h1 ⟨by omega, by omega⟩

/-!  Odd-even transposition sorting network -/

private def oeStep {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ) (a : Fin n → α) : Fin n → α :=
  fun i =>
    if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < n then
      min (a i) (a ⟨i.val + 1, h1.2⟩)
    else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
      max (a ⟨i.val - 1, by omega⟩) (a i)
    else a i

private def oeSort {n : ℕ} {α : Type*} [LinearOrder α] : ℕ → (Fin n → α) → (Fin n → α)
  | 0, a => a
  | t + 1, a => oeStep t (oeSort t a)

private lemma oeStep_comp_mono {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (t : ℕ) (a : Fin n → α) :
    oeStep t (g ∘ a) = g ∘ oeStep t a := by
  funext i
  simp only [oeStep, Function.comp_apply]
  split_ifs with h1 h2
  · exact (hg.map_min).symm
  · exact (hg.map_max).symm
  · rfl

private lemma oeSort_comp_mono {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (k : ℕ) (a : Fin n → α) :
    oeSort k (g ∘ a) = g ∘ oeSort k a := by
  induction k with
  | zero => rfl
  | succ t ih => simp only [oeSort, ih, oeStep_comp_mono hg]

private def oeSwapPerm {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ) (a : Fin n → α) :
    Equiv.Perm (Fin n) := by
  let σ : Fin n → Fin n := fun k =>
    if h1 : k.val % 2 = t % 2 ∧ k.val + 1 < n then
      if a k ≤ a ⟨k.val + 1, h1.2⟩ then k else ⟨k.val + 1, h1.2⟩
    else if h2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2 then
      if a ⟨k.val - 1, by omega⟩ ≤ a k then k else ⟨k.val - 1, by omega⟩
    else k
  have hσ_invol : ∀ k : Fin n, σ (σ k) = k := by
    intro k
    dsimp only [σ]
    by_cases h1 : k.val % 2 = t % 2 ∧ k.val + 1 < n
    · rw [dite_eq_left h1]
      by_cases hle : a k ≤ a ⟨k.val + 1, h1.2⟩
      · rw [ite_eq_left hle, dite_eq_left h1, ite_eq_left hle]
      · rw [ite_eq_right hle]
        have h1' : ¬((k.val + 1) % 2 = t % 2 ∧ k.val + 1 + 1 < n) := by omega
        have h2' : 0 < k.val + 1 ∧ (k.val + 1 - 1) % 2 = t % 2 := by omega
        rw [dite_eq_right h1', dite_eq_left h2']
        have hsub : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
        rw [hsub, ite_eq_right hle]
    · rw [dite_eq_right h1]
      by_cases h2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2
      · rw [dite_eq_left h2]
        by_cases hle : a ⟨k.val - 1, by omega⟩ ≤ a k
        · rw [ite_eq_left hle, dite_eq_right h1, dite_eq_left h2, ite_eq_left hle]
        · rw [ite_eq_right hle]
          have h1' : (k.val - 1) % 2 = t % 2 ∧ (k.val - 1) + 1 < n := by omega
          rw [dite_eq_left h1']
          have hadd : (⟨k.val - 1 + 1, h1'.2⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          rw [hadd, ite_eq_right hle]
      · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
  exact Equiv.mk σ σ hσ_invol hσ_invol

private lemma oeStep_eq_comp_oeSwapPerm {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ)
    (a : Fin n → α) : oeStep t a = a ∘ oeSwapPerm t a := by
  funext k
  simp only [oeStep, oeSwapPerm, Equiv.coe_fn_mk, Function.comp_apply]
  by_cases h1 : k.val % 2 = t % 2 ∧ k.val + 1 < n
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases hle : a k ≤ a ⟨k.val + 1, h1.2⟩
    · rw [ite_eq_left hle, min_eq_left hle]
    · rw [ite_eq_right hle, min_eq_right (le_of_not_ge hle)]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2
    · rw [dite_eq_left h2, dite_eq_left h2]
      by_cases hle : a ⟨k.val - 1, by omega⟩ ≤ a k
      · rw [ite_eq_left hle, max_eq_right hle]
      · rw [ite_eq_right hle, max_eq_left (le_of_not_ge hle)]
    · rw [dite_eq_right h2, dite_eq_right h2]

private lemma oeStep_bijective {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ) {a : Fin n → α}
    (ha : Function.Bijective a) : Function.Bijective (oeStep t a) := by
  rw [oeStep_eq_comp_oeSwapPerm]
  exact ha.comp (oeSwapPerm t a).bijective

private lemma oeSort_bijective {n : ℕ} (k : ℕ) {a : Fin n → Fin n}
    (ha : Function.Bijective a) : Function.Bijective (oeSort k a) := by
  induction k with
  | zero => exact ha
  | succ t ih => exact oeStep_bijective t ih

private def trueCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => b i = true)).card

private def truesFrom {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true)).card

private lemma oeStep_bool_true_iff {n : ℕ} (t : ℕ) (b : Fin n → Bool) (i : Fin n) :
    oeStep t b i = true ↔
      if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < n then
        b i = true ∧ b ⟨i.val + 1, h1.2⟩ = true
      else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
        b ⟨i.val - 1, by omega⟩ = true ∨ b i = true
      else b i = true := by
  simp only [oeStep]
  split_ifs with h1 h2
  · cases b i <;> cases b ⟨i.val + 1, h1.2⟩ <;> decide
  · cases b ⟨i.val - 1, by omega⟩ <;> cases b i <;> decide
  · rfl

private lemma truesFrom_oeStep_eq {n : ℕ} (t : ℕ) (b : Fin n → Bool) (i : Fin n)
    (h1 : i.val % 2 = t % 2 ∨ i.val = 0) :
    truesFrom (oeStep t b) i = truesFrom b i := by
  have hpair : ∀ k : Fin n, (hk : k.val % 2 = t % 2 ∧ k.val + 1 < n) →
      (i ≤ k ↔ i ≤ (⟨k.val + 1, hk.2⟩ : Fin n)) := by
    intro k hk
    constructor
    · intro hik; exact le_trans hik (Nat.le_succ k.val)
    · intro hik
      change i.val ≤ k.val
      change i.val ≤ k.val + 1 at hik
      rcases h1 with hpar | h0 <;> omega
  let σ := oeSwapPerm t b
  have hσ_ge : ∀ k : Fin n, i ≤ σ k ↔ i ≤ k := by
    intro k
    simp only [σ, oeSwapPerm, Equiv.coe_fn_mk]
    by_cases hk1 : k.val % 2 = t % 2 ∧ k.val + 1 < n
    · rw [dite_eq_left hk1]
      split_ifs
      · rfl
      · exact (hpair k hk1).symm
    · rw [dite_eq_right hk1]
      by_cases hk2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2
      · rw [dite_eq_left hk2]
        split_ifs
        · rfl
        · have hsub : (k.val - 1) % 2 = t % 2 ∧ (k.val - 1) + 1 < n := by omega
          have hadd : (⟨k.val - 1 + 1, hsub.2⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          simpa [hadd] using hpair ⟨k.val - 1, by omega⟩ hsub
      · rw [dite_eq_right hk2]
  unfold truesFrom
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv σ _ _ ?_
  intro k
  have hval : oeStep t b k = b (σ k) := by
    rw [oeStep_eq_comp_oeSwapPerm]; rfl
  rw [hval]
  by_cases hik : i ≤ k
  · have h2 : i ≤ σ k := (hσ_ge k).mpr hik
    simp [hik, h2]
  · have h2 : ¬(i ≤ σ k) := fun h => hik ((hσ_ge k).mp h)
    simp [hik, h2]

private lemma trueCount_oeStep {n : ℕ} (t : ℕ) (b : Fin n → Bool) :
    trueCount (oeStep t b) = trueCount b := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have h0 := truesFrom_oeStep_eq t b ⟨0, Nat.pos_of_ne_zero hn⟩ (Or.inr rfl)
    have heq : ∀ c : Fin n → Bool, truesFrom c ⟨0, Nat.pos_of_ne_zero hn⟩ = trueCount c := by
      intro c; simp [truesFrom, trueCount, Fin.le_def]
    rw [← heq, ← heq, h0]

private lemma truesFrom_succ_of_true {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hi : i.val + 1 < n)
    (hbi : b i = true) :
    truesFrom b i = truesFrom b ⟨i.val + 1, hi⟩ + 1 := by
  unfold truesFrom
  have hdisj : Disjoint ({i} : Finset (Fin n))
      (Finset.univ.filter (fun k : Fin n => (⟨i.val + 1, hi⟩ : Fin n) ≤ k ∧ b k = true)) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hle, _⟩; change i.val + 1 ≤ i.val at hle; omega
  have hunion : Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true) =
      {i} ∪ Finset.univ.filter (fun k : Fin n => (⟨i.val + 1, hi⟩ : Fin n) ≤ k ∧ b k = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hbk⟩
      by_cases hki : k = i
      · exact Or.inl hki
      · refine Or.inr ⟨?_, hbk⟩
        change i.val + 1 ≤ k.val
        have : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        change i.val ≤ k.val at hle; omega
    · rintro (rfl | ⟨hle, hbk⟩)
      · exact ⟨le_rfl, hbi⟩
      · exact ⟨le_trans (Nat.le_succ i.val) hle, hbk⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, add_comm]

private lemma truesFrom_succ_of_false {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hi : i.val + 1 < n)
    (hbi : b i = false) :
    truesFrom b i = truesFrom b ⟨i.val + 1, hi⟩ := by
  unfold truesFrom
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hbk⟩
    refine ⟨?_, hbk⟩
    have hki : k ≠ i := fun h => by rw [h, hbi] at hbk; cases hbk
    change i.val + 1 ≤ k.val
    have : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
    change i.val ≤ k.val at hle; omega
  · rintro ⟨hle, hbk⟩
    exact ⟨le_trans (Nat.le_succ i.val) hle, hbk⟩

private lemma truesFrom_pos_of_true {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hbi : b i = true) :
    1 ≤ truesFrom b i := by
  unfold truesFrom
  exact Finset.card_pos.mpr ⟨i, by simp [hbi]⟩

private lemma truesFrom_le_trueCount {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    truesFrom b i ≤ trueCount b := by
  unfold truesFrom trueCount
  exact Finset.card_le_card (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2)

private lemma trueCount_sub_truesFrom_le {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    trueCount b - truesFrom b i ≤ i.val := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true))
      (Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact not_lt_of_ge hk2.1 hk1.1
  have hunion : Finset.univ.filter (fun k : Fin n => b k = true) =
      Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true) ∪
      Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hbk; rcases lt_or_ge k i with h | h; exact Or.inl ⟨h, hbk⟩; exact Or.inr ⟨h, hbk⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hcard : trueCount b = (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true)).card + truesFrom b i := by
    unfold trueCount truesFrom; rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlt_le : (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true)).card ≤ i.val := by
    calc (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true)).card
        ≤ ((Finset.range i.val).image (fun m => if hm : m < n then (⟨m, hm⟩ : Fin n) else i)).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨k.val, hk.1, by simp [k.isLt]⟩
      _ ≤ (Finset.range i.val).card := Finset.card_image_le
      _ = i.val := Finset.card_range i.val
  omega

private lemma oeSort_bool_invariant {n : ℕ} (b : Fin n → Bool) (t : ℕ) :
    ∀ i : Fin n, oeSort t b i = true →
      i.val < n - truesFrom (oeSort t b) i →
      trueCount b + t ≤
        if i.val % 2 = t % 2 then i.val + 2 * truesFrom (oeSort t b) i
        else i.val + 2 * truesFrom (oeSort t b) i - 1 := by
  induction t with
  | zero =>
    intro i hbi _
    have hpos := truesFrom_pos_of_true b i hbi
    have hle := trueCount_sub_truesFrom_le b i
    have htc := truesFrom_le_trueCount b i
    simp only [oeSort, add_zero]
    split_ifs <;> omega
  | succ t ih =>
    intro i hbi hlt
    change oeStep t (oeSort t b) i = true at hbi
    change i.val < n - truesFrom (oeStep t (oeSort t b)) i at hlt
    change trueCount b + (t + 1) ≤
      if i.val % 2 = (t + 1) % 2 then i.val + 2 * truesFrom (oeStep t (oeSort t b)) i
      else i.val + 2 * truesFrom (oeStep t (oeSort t b)) i - 1
    set c := oeSort t b
    by_cases h1 : i.val % 2 = t % 2 ∧ i.val + 1 < n
    · have hpair_t : c i = true ∧ c ⟨i.val + 1, h1.2⟩ = true := by
        have := (oeStep_bool_true_iff t c i).mp hbi
        simpa [h1] using this
      have hj_eq : truesFrom (oeStep t c) i = truesFrom c i :=
        truesFrom_oeStep_eq t c i (Or.inl h1.1)
      have hj_succ : truesFrom c i = truesFrom c ⟨i.val + 1, h1.2⟩ + 1 :=
        truesFrom_succ_of_true c i h1.2 hpair_t.1
      have hlt_succ : (⟨i.val + 1, h1.2⟩ : Fin n).val < n - truesFrom c ⟨i.val + 1, h1.2⟩ := by
        dsimp; rw [hj_eq, hj_succ] at hlt; omega
      have ih_succ := ih ⟨i.val + 1, h1.2⟩ hpair_t.2 hlt_succ
      have hpar_succ : ¬((i.val + 1) % 2 = t % 2) := by omega
      have hpar_next : ¬(i.val % 2 = (t + 1) % 2) := by omega
      simp only [hpar_succ, ↓reduceIte] at ih_succ
      simp only [hpar_next, ↓reduceIte]
      rw [hj_eq, hj_succ]
      omega
    · by_cases h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
      · have hpar_next : i.val % 2 = (t + 1) % 2 := by omega
        simp only [hpar_next, ↓reduceIte]
        have hprev_lt : i.val - 1 + 1 < n := by omega
        let im1 : Fin n := ⟨i.val - 1, by omega⟩
        have him1_add : (⟨im1.val + 1, hprev_lt⟩ : Fin n) = i := Fin.ext (by dsimp [im1]; omega)
        have hj_im1 : truesFrom (oeStep t c) im1 = truesFrom c im1 :=
          truesFrom_oeStep_eq t c im1 (Or.inl h2.2)
        have hor : c im1 = true ∨ c i = true := by
          have := (oeStep_bool_true_iff t c i).mp hbi
          simpa [h1, h2] using this
        by_cases hci : c i = true
        · have hj_eq : truesFrom (oeStep t c) i = truesFrom c i := by
            cases hcm : c im1
            · have hstep_im1 : oeStep t c im1 = false := by
                simp [oeStep, im1, h2.2, hprev_lt, him1_add, hcm, hci]
              have h1' := truesFrom_succ_of_false (oeStep t c) im1 hprev_lt hstep_im1
              have h2' := truesFrom_succ_of_false c im1 hprev_lt hcm
              rw [him1_add] at h1' h2'
              omega
            · have hstep_im1 : oeStep t c im1 = true := by
                simp [oeStep, im1, h2.2, hprev_lt, him1_add, hcm, hci]
              have h1' := truesFrom_succ_of_true (oeStep t c) im1 hprev_lt hstep_im1
              have h2' := truesFrom_succ_of_true c im1 hprev_lt hcm
              rw [him1_add] at h1' h2'
              omega
          have hlt_i : i.val < n - truesFrom c i := by rw [← hj_eq]; exact hlt
          have ih_i := ih i hci hlt_i
          have hpar_not : ¬(i.val % 2 = t % 2) := by omega
          simp only [hpar_not, ↓reduceIte] at ih_i
          rw [hj_eq]; omega
        · have hci_f : c i = false := Bool.eq_false_iff.mpr hci
          have hcm : c im1 = true := hor.resolve_right hci
          have hstep_im1 : oeStep t c im1 = false := by
            simp [oeStep, im1, h2.2, hprev_lt, him1_add, hcm, hci_f]
          have h1' := truesFrom_succ_of_false (oeStep t c) im1 hprev_lt hstep_im1
          rw [him1_add] at h1'
          have hj_eq : truesFrom (oeStep t c) i = truesFrom c im1 := by omega
          have hlt_im1 : im1.val < n - truesFrom c im1 := by
            dsimp [im1]; rw [← hj_eq]; omega
          have ih_im1 := ih im1 hcm hlt_im1
          have hpar_im1 : im1.val % 2 = t % 2 := h2.2
          simp only [hpar_im1, ↓reduceIte] at ih_im1
          have hval_im1 : im1.val = i.val - 1 := rfl
          rw [hval_im1] at ih_im1
          rw [hj_eq]; omega
      · have hci : c i = true := by
          have := (oeStep_bool_true_iff t c i).mp hbi
          simpa [h1, h2] using this
        have hj_eq : truesFrom (oeStep t c) i = truesFrom c i := by
          apply truesFrom_oeStep_eq t c i
          by_cases h0 : i.val = 0
          · exact Or.inr h0
          · left; omega
        have hlt_i : i.val < n - truesFrom c i := by rw [← hj_eq]; exact hlt
        have hpos_j := truesFrom_pos_of_true c i hci
        have hi_succ : i.val + 1 < n := by omega
        have hpar_ne : i.val % 2 ≠ t % 2 := fun hp => h1 ⟨hp, hi_succ⟩
        have hi0 : i.val = 0 := by
          by_contra hne
          exact h2 ⟨Nat.pos_of_ne_zero hne, by omega⟩
        have ht_odd : ¬(i.val % 2 = t % 2) := by omega
        have hpar_next : i.val % 2 = (t + 1) % 2 := by omega
        have ih_i := ih i hci hlt_i
        simp only [ht_odd, ↓reduceIte] at ih_i
        simp only [hpar_next, ↓reduceIte]
        rw [hj_eq]; omega

private lemma oeSort_bool_mono {n : ℕ} (b : Fin n → Bool) :
    Monotone (oeSort n b) := by
  intro i k hik
  by_contra hnot
  have hbi : oeSort n b i = true := by
    cases hi : oeSort n b i <;> cases hk : oeSort n b k <;> simp_all
  have hbk : oeSort n b k = false := by
    cases hi : oeSort n b i <;> cases hk : oeSort n b k <;> simp_all
  have hlt : i.val < n - truesFrom (oeSort n b) i := by
    have hsub : Finset.univ.filter (fun x : Fin n => i ≤ x ∧ oeSort n b x = true) ⊆
        (Finset.univ.filter (fun x : Fin n => i ≤ x)).erase k := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hxk; rw [hxk, hbk] at hx; cases hx.2
      · simp [hx.1]
    have hmem_k : k ∈ Finset.univ.filter (fun x : Fin n => i ≤ x) := by simp [hik]
    have hcard_lt : truesFrom (oeSort n b) i < (Finset.univ.filter (fun x : Fin n => i ≤ x)).card := by
      unfold truesFrom
      calc (Finset.univ.filter (fun x : Fin n => i ≤ x ∧ oeSort n b x = true)).card
          ≤ ((Finset.univ.filter (fun x : Fin n => i ≤ x)).erase k).card := Finset.card_le_card hsub
        _ < (Finset.univ.filter (fun x : Fin n => i ≤ x)).card := Finset.card_erase_lt_of_mem hmem_k
    have hcard_le : (Finset.univ.filter (fun x : Fin n => i ≤ x)).card ≤ n - i.val := by
      calc (Finset.univ.filter (fun x : Fin n => i ≤ x)).card
          ≤ ((Finset.Ico i.val n).image (fun m => if hm : m < n then (⟨m, hm⟩ : Fin n) else i)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_image, Finset.mem_Ico]
            exact ⟨x.val, ⟨hx, x.isLt⟩, by simp [x.isLt]⟩
        _ ≤ (Finset.Ico i.val n).card := Finset.card_image_le
        _ = n - i.val := Nat.card_Ico i.val n
    omega
  have hinv := oeSort_bool_invariant b n i hbi hlt
  have htc_eq : trueCount (oeSort n b) = trueCount b := by
    have : ∀ t, trueCount (oeSort t b) = trueCount b := by
      intro t; induction t with
      | zero => rfl
      | succ s ihs => exact (trueCount_oeStep s (oeSort s b)).trans ihs
    exact this n
  have hj_le : truesFrom (oeSort n b) i ≤ trueCount b := by
    rw [← htc_eq]; exact truesFrom_le_trueCount (oeSort n b) i
  split_ifs at hinv <;> omega

private lemma oeSort_mono {n : ℕ} (a : Fin n → Fin n) :
    Monotone (oeSort n a) := by
  intro i j hij
  by_contra hlt
  push Not at hlt
  let g : Fin n → Bool := fun x => decide (oeSort n a i ≤ x)
  have hg : Monotone g := by
    intro x y hxy
    simp only [g]
    by_cases hx : oeSort n a i ≤ x
    · simp [hx, le_trans hx hxy]
    · simp [hx]
  have hmono := oeSort_bool_mono (g ∘ a) hij
  rw [oeSort_comp_mono hg] at hmono
  simp only [Function.comp_apply, g, le_refl, decide_true] at hmono
  have hfalse : decide (oeSort n a i ≤ oeSort n a j) = false := by
    simp [not_le.mpr hlt]
  rw [hfalse] at hmono
  exact Bool.noConfusion (hmono rfl)

private lemma oeSort_perm_eq_id {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oeSort n (π : Fin n → Fin n) = id := by
  have hmono := oeSort_mono (π : Fin n → Fin n)
  have hbij := oeSort_bijective n π.bijective
  have hstrict : StrictMono (oeSort n (π : Fin n → Fin n)) := hmono.strictMono_of_injective hbij.1
  funext i
  have hle : ∀ k : Fin n, k.val ≤ (oeSort n (π : Fin n → Fin n) k).val := by
    suffices ∀ (m : ℕ) (hm : m < n), m ≤ (oeSort n (π : Fin n → Fin n) ⟨m, hm⟩).val from
      fun k => this k.val k.isLt
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : oeSort n (π : Fin n → Fin n) ⟨m, by omega⟩ <
          oeSort n (π : Fin n → Fin n) ⟨m + 1, hm⟩ :=
        hstrict (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have ihm := ih (by omega)
      change (oeSort n (π : Fin n → Fin n) ⟨m, by omega⟩).val <
        (oeSort n (π : Fin n → Fin n) ⟨m + 1, hm⟩).val at hlt
      omega
  have hge : ∀ k : Fin n, (oeSort n (π : Fin n → Fin n) k).val ≤ k.val := by
    intro k
    by_contra hgt
    push Not at hgt
    have hcard_lt : (Finset.univ.filter (fun y : Fin n => k < y)).card <
        (Finset.univ.filter (fun x : Fin n => k ≤ x)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact le_of_lt hx, ?_⟩
      intro heq
      have hk : k ∈ Finset.univ.filter (fun x : Fin n => k ≤ x) := by simp
      rw [← heq] at hk
      simp at hk
    have hle_card : (Finset.univ.filter (fun x : Fin n => k ≤ x)).card ≤
        (Finset.univ.filter (fun y : Fin n => k < y)).card := by
      calc (Finset.univ.filter (fun x : Fin n => k ≤ x)).card
          = ((Finset.univ.filter (fun x : Fin n => k ≤ x)).image (oeSort n (π : Fin n → Fin n))).card :=
            (Finset.card_image_of_injective _ hbij.1).symm
        _ ≤ (Finset.univ.filter (fun y : Fin n => k < y)).card := by
            apply Finset.card_le_card
            intro y hy
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rcases hy with ⟨x, hkx, rfl⟩
            exact lt_of_lt_of_le hgt (hmono hkx)
    omega
  exact Fin.ext (le_antisymm (hge i) (hle i))

/-!  Bottom-up basis change (for Phase 1) -/

private def binVal {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  ∑ k : Fin n, (v k).val * 2 ^ k.val

private lemma binVal_lt_pow {n : ℕ} (v : Fin n → ZMod 2) (c : ℕ)
    (h0 : ∀ k : Fin n, c ≤ k.val → v k = 0) :
    binVal v < 2 ^ c := by
  unfold binVal
  have h1 : ∑ k : Fin n, (v k).val * 2 ^ k.val ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < c), 2 ^ k.val := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < c)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬k.val < c), (v k).val * 2 ^ k.val = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      rw [h0 k hk]; simp
    rw [hzero, add_zero]
    apply Finset.sum_le_sum
    intro k _
    have hv : (v k).val ≤ 1 := by have := ZMod.val_lt (v k); omega
    nlinarith [Nat.pow_pos (a := 2) (n := k.val) (by norm_num)]
  have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < c), 2 ^ k.val ≤
      ∑ m ∈ Finset.range c, 2 ^ m := by
    have hinj : Set.InjOn (fun k : Fin n => k.val)
        (Finset.univ.filter (fun k : Fin n => k.val < c) : Set (Fin n)) :=
      fun _ _ _ _ h => Fin.ext h
    rw [← Finset.sum_image (f := fun m => 2 ^ m) (g := fun k : Fin n => k.val) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr hk
    · intro _ _ _; exact Nat.zero_le _
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; omega
  have := hgeom c
  omega

private lemma pow_le_binVal {n : ℕ} (v : Fin n → ZMod 2) (c : Fin n) (hc : v c = 1) :
    2 ^ c.val ≤ binVal v := by
  unfold binVal
  have hmem : c ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ c
  have hle := Finset.single_le_sum (f := fun k : Fin n => (v k).val * 2 ^ k.val)
    (fun k _ => Nat.zero_le _) hmem
  rw [hc] at hle
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1, one_mul] at hle
  exact hle

private lemma exists_upper_nw_decomp {n : ℕ} (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdet : U.det ≠ 0) :
    ∃ (A0 W : Matrix (Fin n) (Fin n) (ZMod 2)) (π : Equiv.Perm (Fin n)),
      A0 * W = U ∧
      (∀ k : Fin n, W k ⟨n - 1 - k.val, by omega⟩ = 1 ∧
        ∀ c : Fin n, n - 1 - k.val < c.val → W k c = 0) ∧
      (∀ h i : Fin n, h < i → A0 i (π h) = 0) := by
  let S : Fin n → Finset (Fin n → ZMod 2) := fun i =>
    Finset.univ.filter (fun c : Fin n → ZMod 2 => c i = 1 ∧ ∀ j : Fin n, j < i → c j = 0)
  have hS_ne : ∀ i : Fin n, (S i).Nonempty := by
    intro i
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, true_and]
    intro j hj; simp [ne_of_lt hj]
  have hmin : ∀ i : Fin n, ∃ c ∈ S i, ∀ d ∈ S i,
      binVal (Matrix.vecMul c U) ≤ binVal (Matrix.vecMul d U) :=
    fun i => Finset.exists_min_image (S i) (fun c => binVal (Matrix.vecMul c U)) (hS_ne i)
  choose T hT_mem hT_min using hmin
  let Tmat : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of T
  have hT_diag : ∀ i : Fin n, Tmat i i = 1 := fun i => (Finset.mem_filter.mp (hT_mem i)).2.1
  have hT_upper : ∀ i j : Fin n, j < i → Tmat i j = 0 := fun i j hij =>
    (Finset.mem_filter.mp (hT_mem i)).2.2 j hij
  let V : Matrix (Fin n) (Fin n) (ZMod 2) := Tmat * U
  have hV_row : ∀ i : Fin n, V i = Matrix.vecMul (T i) U := by
    intro i; ext k; simp [V, Tmat, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hV_ne : ∀ i : Fin n, ∃ k : Fin n, V i k = 1 := by
    intro i
    by_contra hall
    push Not at hall
    have hzero : Matrix.vecMul (T i) U = 0 := by
      ext k
      have hk := hall k
      rw [hV_row i] at hk
      exact (zmod2_cases (Matrix.vecMul (T i) U k)).resolve_right hk
    have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hdet
    have hTi0 : T i = 0 := by
      have := congrArg (fun v => Matrix.vecMul v U⁻¹) hzero
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U hU_unit, Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact this
    have h1 := hT_diag i
    change T i i = 1 at h1
    rw [hTi0] at h1
    exact zero_ne_one h1
  have hpiv : ∀ i : Fin n, ∃ c : Fin n, V i c = 1 ∧ ∀ k : Fin n, c < k → V i k = 0 := by
    intro i
    let P := Finset.univ.filter (fun k : Fin n => V i k = 1)
    have hP : P.Nonempty := by
      rcases hV_ne i with ⟨k, hk⟩; exact ⟨k, by simp [P, hk]⟩
    refine ⟨P.max' hP, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
    · intro k hk
      have hk_not : k ∉ P := fun hmem => not_lt_of_ge (Finset.le_max' P k hmem) hk
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
      exact (zmod2_cases (V i k)).resolve_right hk_not
  choose piv hpiv1 hpiv0 using hpiv
  have hpiv_lt_contra : ∀ a b : Fin n, a < b → piv a = piv b → False := by
    intro a b hlt hab
    have hsum_mem : (T a + T b) ∈ S a := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply]
        rw [show T a a = 1 from hT_diag a, show T b a = 0 from hT_upper b a hlt, add_zero]
      · intro j hj
        simp only [Pi.add_apply]
        rw [show T a j = 0 from hT_upper a j hj,
            show T b j = 0 from hT_upper b j (lt_trans hj hlt), add_zero]
    have hmin_a := hT_min a (T a + T b) hsum_mem
    have hrow_sum : Matrix.vecMul (T a + T b) U = V a + V b := by
      rw [Matrix.add_vecMul, hV_row a, hV_row b]
    have hlt_pow : binVal (V a + V b) < 2 ^ (piv a).val := by
      apply binVal_lt_pow
      intro k hk
      simp only [Pi.add_apply]
      by_cases hkeq : k.val = (piv a).val
      · have hk1 : k = piv a := Fin.ext hkeq
        have hk2 : k = piv b := hk1.trans hab
        rw [hk1, hpiv1 a, ← hk1, hk2, hpiv1 b, zmod2_add_self]
      · have hgt : piv a < k := lt_of_le_of_ne hk (fun h => hkeq (congrArg Fin.val h).symm)
        have hgtb : piv b < k := by rw [← hab]; exact hgt
        rw [hpiv0 a k hgt, hpiv0 b k hgtb, add_zero]
    have hge_pow : 2 ^ (piv a).val ≤ binVal (V a) := pow_le_binVal (V a) (piv a) (hpiv1 a)
    rw [hrow_sum, ← hV_row a] at hmin_a
    omega
  have hpiv_inj : Function.Injective piv := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (hpiv_lt_contra a b hlt)
    · exact heq
    · exact absurd hab.symm (hpiv_lt_contra b a hgt)
  let rev : Equiv.Perm (Fin n) := Equiv.mk
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => Fin.ext (by dsimp; omega))
    (fun k => Fin.ext (by dsimp; omega))
  let pivPerm : Equiv.Perm (Fin n) := Equiv.ofBijective piv (Finite.injective_iff_bijective.mp hpiv_inj)
  let π : Equiv.Perm (Fin n) := pivPerm.trans rev
  let W : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of (fun k c => V (π.symm k) c)
  have hW_nw : ∀ k : Fin n, W k ⟨n - 1 - k.val, by omega⟩ = 1 ∧
      ∀ c : Fin n, n - 1 - k.val < c.val → W k c = 0 := by
    intro k
    have hpiv_k : piv (π.symm k) = ⟨n - 1 - k.val, by omega⟩ := by
      have h1 : π (π.symm k) = k := π.apply_symm_apply k
      have h2 : rev (piv (π.symm k)) = k := h1
      have h3 := congrArg Fin.val h2
      dsimp [rev] at h3
      exact Fin.ext (by dsimp; omega)
    constructor
    · change V (π.symm k) ⟨n - 1 - k.val, by omega⟩ = 1
      rw [← hpiv_k]; exact hpiv1 (π.symm k)
    · intro c hc
      change V (π.symm k) c = 0
      apply hpiv0 (π.symm k) c
      rw [hpiv_k]; exact hc
  have hT_bt : Tmat.BlockTriangular id := by
    intro i j hij; exact hT_upper i j hij
  have hT_det : Tmat.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hT_bt]
    apply Finset.prod_eq_one
    intro i _; exact hT_diag i
  have hT_unit : IsUnit Tmat.det := by rw [hT_det]; exact isUnit_one
  have hTinv_upper : ∀ i j : Fin n, j < i → Tmat⁻¹ i j = 0 := by
    intro i j hij
    have hmul : Tmat * Tmat⁻¹ = 1 := Matrix.mul_nonsing_inv Tmat hT_unit
    suffices ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → j < i → Tmat⁻¹ i j = 0 from
      this (n - 1 - i.val) i rfl hij
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd hij
      have hrow := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right (ne_of_gt hij)] at hrow
      have hsum : ∑ k : Fin n, Tmat i k * Tmat⁻¹ k j = Tmat i i * Tmat⁻¹ i j := by
        apply Finset.sum_eq_single i
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hT_upper i k hlt, zero_mul]
          · have hdk : n - 1 - k.val < d := by omega
            rw [ih (n - 1 - k.val) hdk k rfl (lt_trans hij hgt), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, hT_diag i, one_mul] at hrow
      exact hrow
  let Pπ : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of (fun i k => if k = π i then 1 else 0)
  have hPW : Pπ * W = V := by
    ext i c
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
    · simp [Pπ, W]
    · intro k _ hk; simp [Pπ, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let A0 : Matrix (Fin n) (Fin n) (ZMod 2) := Tmat⁻¹ * Pπ
  refine ⟨A0, W, π, ?_, hW_nw, ?_⟩
  · calc A0 * W = Tmat⁻¹ * (Pπ * W) := Matrix.mul_assoc _ _ _
      _ = Tmat⁻¹ * (Tmat * U) := by rw [hPW]
      _ = (Tmat⁻¹ * Tmat) * U := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * U := by rw [Matrix.nonsing_inv_mul Tmat hT_unit]
      _ = U := Matrix.one_mul U
  · intro h i hhi
    change (Tmat⁻¹ * Pπ) i (π h) = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single h]
    · simp [Pπ, hTinv_upper i h hhi]
    · intro k _ hkh
      have hne : π h ≠ π k := fun heq => hkh (π.injective heq).symm
      simp [Pπ, hne]
    · intro hm; exact absurd (Finset.mem_univ h) hm

/-!  Phase 1: Clearing Network (depth 2n) -/

private def phase1Step {n : ℕ} (t : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (lbl : Fin n → Fin n) :
    List (Fin n × Fin n) × List (Fin n × Fin n) :=
  let f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      let k := lbl ip1
      if A ip1 k = 0 then none
      else if A i k = 1 then some true
      else some false
    else none
  let f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      let k := lbl ip1
      if A ip1 k = 0 then none
      else if A i k = 1 then none
      else some true
    else none
  (oeFilterMap n t f1, oeFilterMap n t f2)

private lemma phase1Step_preserves {n : ℕ} (t : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (lbl : Fin n → Fin n)
    (hinv : ∀ h i : Fin n, h < i → A i (lbl h) = 0) :
    let g := phase1Step t A lbl
    let A' := layerMat g.2 * (layerMat g.1 * A)
    let lbl' := oeStep t lbl
    ValidLayer g.1 ∧ ValidLayer g.2 ∧
      (∀ h i : Fin n, h < i → A' i (lbl' h) = 0) := by
  dsimp only [phase1Step]
  set f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      let k := lbl ip1
      if A ip1 k = 0 then none
      else if A i k = 1 then some true
      else some false
    else none
  set f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      let k := lbl ip1
      if A ip1 k = 0 then none
      else if A i k = 1 then none
      else some true
    else none
  set A1 := layerMat (oeFilterMap n t f1) * A
  set A2 := layerMat (oeFilterMap n t f2) * A1
  refine ⟨validLayer_oeFilterMap n t f1, validLayer_oeFilterMap n t f2, ?_⟩
  have hpair_zero : ∀ (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (c : Fin n),
      A i c = 0 → A ⟨i.val + 1, hi⟩ c = 0 →
      A2 i c = 0 ∧ A2 ⟨i.val + 1, hi⟩ c = 0 := by
    intro i hpar hi c h0 h1
    have hp1 := oeFilterMap_mul_pair f1 A i hpar hi c
    have hp2 := oeFilterMap_mul_pair f2 A1 i hpar hi c
    have hA1 : A1 i c = 0 ∧ A1 ⟨i.val + 1, hi⟩ c = 0 := by
      cases hf1 : f1 i hi with
      | none => simp only [hf1] at hp1; exact ⟨hp1.1.trans h0, hp1.2.trans h1⟩
      | some b => cases b <;> simp only [hf1] at hp1 <;> simp [A1, hp1.1, hp1.2, h0, h1]
    cases hf2 : f2 i hi with
    | none => simp only [hf2] at hp2; exact ⟨hp2.1.trans hA1.1, hp2.2.trans hA1.2⟩
    | some b => cases b <;> simp only [hf2] at hp2 <;> simp [A2, hp2.1, hp2.2, hA1.1, hA1.2]
  have hpair_kill : ∀ (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n),
      lbl ⟨i.val + 1, hi⟩ < lbl i →
      A2 ⟨i.val + 1, hi⟩ (lbl ⟨i.val + 1, hi⟩) = 0 := by
    intro i hpar hi hgt
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    let k := lbl ip1
    have hp1 := oeFilterMap_mul_pair f1 A i hpar hi k
    have hp2 := oeFilterMap_mul_pair f2 A1 i hpar hi k
    by_cases hAip1 : A ip1 k = 0
    · have hf1 : f1 i hi = none := by simp [f1, ip1, k, hgt, hAip1]
      have hf2 : f2 i hi = none := by simp [f2, ip1, k, hgt, hAip1]
      rw [hf1] at hp1; rw [hf2] at hp2
      exact hp2.2.trans (hp1.2.trans hAip1)
    · have hAip1_1 : A ip1 k = 1 := (zmod2_cases (A ip1 k)).resolve_left hAip1
      by_cases hAi : A i k = 1
      · have hf1 : f1 i hi = some true := by simp [f1, ip1, k, hgt, hAip1, hAi]
        have hf2 : f2 i hi = none := by simp [f2, ip1, k, hgt, hAip1, hAi]
        rw [hf1] at hp1; rw [hf2] at hp2
        change (layerMat (oeFilterMap n t f2) * A1) ip1 k = 0
        rw [hp2.2]; change (layerMat (oeFilterMap n t f1) * A) ip1 k = 0
        rw [hp1.2, hAip1_1, hAi, zmod2_add_self]
      · have hAi0 : A i k = 0 := (zmod2_cases (A i k)).resolve_right hAi
        have hf1 : f1 i hi = some false := by simp [f1, ip1, k, hgt, hAip1, hAi]
        have hf2 : f2 i hi = some true := by simp [f2, ip1, k, hgt, hAip1, hAi]
        rw [hf1] at hp1; rw [hf2] at hp2
        change (layerMat (oeFilterMap n t f2) * A1) ip1 k = 0
        rw [hp2.2]
        change (layerMat (oeFilterMap n t f1) * A) ip1 k + (layerMat (oeFilterMap n t f1) * A) i k = 0
        rw [hp1.2, hp1.1, hAip1_1, hAi0, zero_add, zmod2_add_self]
  intro h i hhi
  have hsrc : ∃ h0 : Fin n, oeStep t lbl h = lbl h0 ∧
      ((h.val % 2 = t % 2 ∧ h.val + 1 < n ∧ (h0 = h ∨ h0.val = h.val + 1)) ∨
       (0 < h.val ∧ (h.val - 1) % 2 = t % 2 ∧ (h0 = h ∨ h0.val = h.val - 1)) ∨
       h0 = h) := by
    simp only [oeStep]
    split_ifs with h1 h2
    · rcases le_total (lbl h) (lbl ⟨h.val + 1, h1.2⟩) with hle | hle
      · exact ⟨h, min_eq_left hle, Or.inl ⟨h1.1, h1.2, Or.inl rfl⟩⟩
      · exact ⟨⟨h.val + 1, h1.2⟩, min_eq_right hle, Or.inl ⟨h1.1, h1.2, Or.inr rfl⟩⟩
    · rcases le_total (lbl ⟨h.val - 1, by omega⟩) (lbl h) with hle | hle
      · exact ⟨h, max_eq_right hle, Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)⟩
      · exact ⟨⟨h.val - 1, by omega⟩, max_eq_left hle, Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩)⟩
    · exact ⟨h, rfl, Or.inr (Or.inr rfl)⟩
  by_cases hsame : h.val % 2 = t % 2 ∧ i.val = h.val + 1
  · have hi_lt : h.val + 1 < n := by omega
    have hi_eq : i = ⟨h.val + 1, hi_lt⟩ := Fin.ext hsame.2
    subst hi_eq
    by_cases hgt : lbl ⟨h.val + 1, hi_lt⟩ < lbl h
    · have hlbl : oeStep t lbl h = lbl ⟨h.val + 1, hi_lt⟩ := by
        simp [oeStep, hsame.1, hi_lt, min_eq_right (le_of_lt hgt)]
      rw [hlbl]
      exact hpair_kill h hsame.1 hi_lt hgt
    · have hle : lbl h ≤ lbl ⟨h.val + 1, hi_lt⟩ := not_lt.mp hgt
      have hlbl : oeStep t lbl h = lbl h := by
        simp [oeStep, hsame.1, hi_lt, min_eq_left hle]
      rw [hlbl]
      have hf1 : f1 h hi_lt = none := by simp [f1, not_lt.mpr hle]
      have hf2 : f2 h hi_lt = none := by simp [f2, not_lt.mpr hle]
      have hp1 := oeFilterMap_mul_pair f1 A h hsame.1 hi_lt (lbl h)
      have hp2 := oeFilterMap_mul_pair f2 A1 h hsame.1 hi_lt (lbl h)
      rw [hf1] at hp1; rw [hf2] at hp2
      exact hp2.2.trans (hp1.2.trans (hinv h ⟨h.val + 1, hi_lt⟩ (by show h.val < h.val + 1; omega)))
  · rcases hsrc with ⟨h0, hh0, hcase⟩
    rw [hh0]
    by_cases hi1 : i.val % 2 = t % 2 ∧ i.val + 1 < n
    · have hlt_i : h0 < i := by
        change h0.val < i.val
        change h.val < i.val at hhi
        rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
      exact (hpair_zero i hi1.1 hi1.2 (lbl h0) (hinv h0 i hlt_i)
        (hinv h0 ⟨i.val + 1, hi1.2⟩ (lt_trans hlt_i (by show i.val < i.val + 1; omega)))).1
    · by_cases hi2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
      · let im1 : Fin n := ⟨i.val - 1, by omega⟩
        have him1_lt : im1.val + 1 < n := by dsimp [im1]; omega
        have him1_eq : (⟨im1.val + 1, him1_lt⟩ : Fin n) = i := Fin.ext (by dsimp [im1]; omega)
        have hlt_im1 : h0 < im1 := by
          change h0.val < i.val - 1
          change h.val < i.val at hhi
          rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
        have hz := hpair_zero im1 hi2.2 him1_lt (lbl h0) (hinv h0 im1 hlt_im1)
          (by rw [him1_eq]; exact hinv h0 i (lt_trans hlt_im1 (by show i.val - 1 < i.val; omega)))
        rw [him1_eq] at hz
        exact hz.2
      · have hlt_i : h0 < i := by
          change h0.val < i.val
          change h.val < i.val at hhi
          rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
        have h1' := oeFilterMap_mul_unpaired f1 A i hi1 hi2 (lbl h0)
        have h2' := oeFilterMap_mul_unpaired f2 A1 i hi1 hi2 (lbl h0)
        exact h2'.trans (h1'.trans (hinv h0 i hlt_i))

private lemma phase1_exists {n : ℕ} (A0 : Matrix (Fin n) (Fin n) (ZMod 2))
    (π : Equiv.Perm (Fin n))
    (hinv0 : ∀ h i : Fin n, h < i → A0 i (π h) = 0) :
    ∃ layers : List (List (Fin n × Fin n)),
      layers.length = 2 * n ∧
      (∀ L ∈ layers, ValidLayer L) ∧
      ∀ h i : Fin n, h < i → (layers.foldl (fun cur L => layerMat L * cur) A0) i h = 0 := by
  suffices ∀ k : ℕ, ∃ layers : List (List (Fin n × Fin n)),
      layers.length = 2 * k ∧
      (∀ L ∈ layers, ValidLayer L) ∧
      ∀ h i : Fin n, h < i →
        (layers.foldl (fun cur L => layerMat L * cur) A0) i (oeSort k (π : Fin n → Fin n) h) = 0 by
    rcases this n with ⟨layers, hlen, hval, hA⟩
    refine ⟨layers, hlen, hval, ?_⟩
    intro h i hhi
    have := hA h i hhi
    rwa [oeSort_perm_eq_id π] at this
  intro k
  induction k with
  | zero => exact ⟨[], rfl, by simp, hinv0⟩
  | succ t ih =>
    rcases ih with ⟨layers, hlen, hval, hinv⟩
    set A := layers.foldl (fun cur L => layerMat L * cur) A0
    set g := phase1Step t A (oeSort t (π : Fin n → Fin n))
    have hstep := phase1Step_preserves t A (oeSort t (π : Fin n → Fin n)) hinv
    refine ⟨layers ++ [g.1, g.2], by simp [hlen]; omega, ?_, ?_⟩
    · intro L hL
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with hL | rfl | rfl
      · exact hval L hL
      · exact hstep.1
      · exact hstep.2.1
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep.2.2

/-!  Phase 2: Reversal Network (depth 3n) -/

private def phase2Step {n : ℕ} (t : ℕ)
    (N : Matrix (Fin n) (Fin n) (ZMod 2)) (lbl : Fin n → Fin n) :
    List (Fin n × Fin n) × List (Fin n × Fin n) × List (Fin n × Fin n) :=
  let f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some true else none
  let f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some false else none
  let f3 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      if N i (lbl ip1) = 0 then some true else none
    else none
  (oeFilterMap n t f1, oeFilterMap n t f2, oeFilterMap n t f3)

private lemma phase2Step_preserves {n : ℕ} (t : ℕ)
    (N : Matrix (Fin n) (Fin n) (ZMod 2)) (lbl : Fin n → Fin n)
    (hinj : Function.Injective lbl)
    (hI1 : ∀ i : Fin n, N i (lbl i) = 1 ∧ ∀ c : Fin n, lbl i < c → N i c = 0)
    (hI2 : ∀ h i : Fin n, h < i → lbl h < lbl i → N i (lbl h) = 0) :
    let g := phase2Step t N lbl
    let N' := layerMat g.2.2 * (layerMat g.2.1 * (layerMat g.1 * N))
    let lbl' := oeStep t lbl
    ValidLayer g.1 ∧ ValidLayer g.2.1 ∧ ValidLayer g.2.2 ∧
      (∀ i : Fin n, N' i (lbl' i) = 1 ∧ ∀ c : Fin n, lbl' i < c → N' i c = 0) ∧
      (∀ h i : Fin n, h < i → lbl' h < lbl' i → N' i (lbl' h) = 0) := by
  dsimp only [phase2Step]
  set f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some true else none
  set f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some false else none
  set f3 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      if N i (lbl ip1) = 0 then some true else none
    else none
  set N1 := layerMat (oeFilterMap n t f1) * N
  set N2 := layerMat (oeFilterMap n t f2) * N1
  set N3 := layerMat (oeFilterMap n t f3) * N2
  have hpair_lt : ∀ (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (c : Fin n),
      lbl ⟨i.val + 1, hi⟩ < lbl i →
      N3 i c = N ⟨i.val + 1, hi⟩ c ∧
      N3 ⟨i.val + 1, hi⟩ c =
        (if N i (lbl ⟨i.val + 1, hi⟩) = 0 then N i c else N i c + N ⟨i.val + 1, hi⟩ c) := by
    intro i hpar hi c hgt
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    have hp1 := oeFilterMap_mul_pair f1 N i hpar hi c
    have hp2 := oeFilterMap_mul_pair f2 N1 i hpar hi c
    have hp3 := oeFilterMap_mul_pair f3 N2 i hpar hi c
    have hf1 : f1 i hi = some true := by simp [f1, hgt]
    have hf2 : f2 i hi = some false := by simp [f2, hgt]
    rw [hf1] at hp1; rw [hf2] at hp2
    by_cases hNij : N i (lbl ip1) = 0
    · have hf3 : f3 i hi = some true := by simp [f3, ip1, hgt, hNij]
      rw [hf3] at hp3
      rw [ite_eq_left hNij]
      constructor
      · dsimp only [N3]; rw [hp3.1]; dsimp only [N2]; rw [hp2.1]; dsimp only [N1]; rw [hp1.1, hp1.2]
        have : N i c + (N ip1 c + N i c) = (N i c + N i c) + N ip1 c := by ring
        rw [this, zmod2_add_self, zero_add]
      · dsimp only [N3]; rw [hp3.2]; dsimp only [N2]; rw [hp2.2, hp2.1]; dsimp only [N1]; rw [hp1.2, hp1.1]
        have : (N ip1 c + N i c) + (N i c + (N ip1 c + N i c)) =
            (N ip1 c + N ip1 c) + (N i c + N i c) + N i c := by ring
        rw [this, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    · have hf3 : f3 i hi = none := by simp [f3, ip1, hgt, hNij]
      rw [hf3] at hp3
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNij)]
      constructor
      · dsimp only [N3]; rw [hp3.1]; dsimp only [N2]; rw [hp2.1]; dsimp only [N1]; rw [hp1.1, hp1.2]
        have : N i c + (N ip1 c + N i c) = (N i c + N i c) + N ip1 c := by ring
        rw [this, zmod2_add_self, zero_add]
      · dsimp only [N3]; rw [hp3.2]; dsimp only [N2]; rw [hp2.2]; dsimp only [N1]; rw [hp1.2, add_comm]
  have hpair_ge : ∀ (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (c : Fin n),
      ¬lbl ⟨i.val + 1, hi⟩ < lbl i →
      N3 i c = N i c ∧ N3 ⟨i.val + 1, hi⟩ c = N ⟨i.val + 1, hi⟩ c := by
    intro i hpar hi c hle
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    have hp1 := oeFilterMap_mul_pair f1 N i hpar hi c
    have hp2 := oeFilterMap_mul_pair f2 N1 i hpar hi c
    have hp3 := oeFilterMap_mul_pair f3 N2 i hpar hi c
    have hf1 : f1 i hi = none := by simp [f1, hle]
    have hf2 : f2 i hi = none := by simp [f2, hle]
    have hf3 : f3 i hi = none := by simp [f3, hle]
    rw [hf1] at hp1; rw [hf2] at hp2; rw [hf3] at hp3
    exact ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2)⟩
  have hunpaired_eq : ∀ (r : Fin n) (h1 : ¬(r.val % 2 = t % 2 ∧ r.val + 1 < n))
      (h2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t % 2)) (c : Fin n), N3 r c = N r c := by
    intro r h1 h2 c
    exact (oeFilterMap_mul_unpaired f3 N2 r h1 h2 c).trans
      ((oeFilterMap_mul_unpaired f2 N1 r h1 h2 c).trans
        (oeFilterMap_mul_unpaired f1 N r h1 h2 c))
  refine ⟨validLayer_oeFilterMap n t f1, validLayer_oeFilterMap n t f2,
    validLayer_oeFilterMap n t f3, ?_, ?_⟩
  · intro r
    by_cases h1 : r.val % 2 = t % 2 ∧ r.val + 1 < n
    · let rp1 : Fin n := ⟨r.val + 1, h1.2⟩
      by_cases hgt : lbl rp1 < lbl r
      · have hlbl : oeStep t lbl r = lbl rp1 := by
          simp [oeStep, h1.1, h1.2, rp1, min_eq_right (le_of_lt hgt)]
        rw [hlbl]
        exact ⟨(hpair_lt r h1.1 h1.2 (lbl rp1) hgt).1.trans (hI1 rp1).1,
               fun c hc => (hpair_lt r h1.1 h1.2 c hgt).1.trans ((hI1 rp1).2 c hc)⟩
      · have hlbl : oeStep t lbl r = lbl r := by
          simp [oeStep, h1.1, h1.2, rp1, min_eq_left (not_lt.mp hgt)]
        rw [hlbl]
        exact ⟨(hpair_ge r h1.1 h1.2 (lbl r) hgt).1.trans (hI1 r).1,
               fun c hc => (hpair_ge r h1.1 h1.2 c hgt).1.trans ((hI1 r).2 c hc)⟩
    · by_cases h2 : 0 < r.val ∧ (r.val - 1) % 2 = t % 2
      · let rm1 : Fin n := ⟨r.val - 1, by omega⟩
        have hrm1_lt : rm1.val + 1 < n := by dsimp [rm1]; omega
        have hrm1_eq : (⟨rm1.val + 1, hrm1_lt⟩ : Fin n) = r := Fin.ext (by dsimp [rm1]; omega)
        by_cases hgt : lbl r < lbl rm1
        · have hlbl : oeStep t lbl r = lbl rm1 := by
            simp [oeStep, h1, h2, rm1, max_eq_left (le_of_lt hgt)]
          rw [hlbl]
          have hpair_c : ∀ c, N3 r c = if N rm1 (lbl r) = 0 then N rm1 c else N rm1 c + N r c := by
            intro c
            have hgt' : lbl ⟨rm1.val + 1, hrm1_lt⟩ < lbl rm1 := by rwa [hrm1_eq]
            have := (hpair_lt rm1 h2.2 hrm1_lt c hgt').2
            rwa [hrm1_eq] at this
          constructor
          · rw [hpair_c (lbl rm1)]
            split_ifs
            · exact (hI1 rm1).1
            · rw [(hI1 rm1).1, (hI1 r).2 (lbl rm1) hgt, add_zero]
          · intro c hc
            rw [hpair_c c]
            split_ifs
            · exact (hI1 rm1).2 c hc
            · rw [(hI1 rm1).2 c hc, (hI1 r).2 c (lt_trans hgt hc), add_zero]
        · have hlbl : oeStep t lbl r = lbl r := by
            simp [oeStep, h1, h2, rm1, max_eq_right (not_lt.mp hgt)]
          rw [hlbl]
          have hpair_c : ∀ c, N3 r c = N r c := by
            intro c
            have hle' : ¬lbl ⟨rm1.val + 1, hrm1_lt⟩ < lbl rm1 := by rwa [hrm1_eq]
            have := (hpair_ge rm1 h2.2 hrm1_lt c hle').2
            rwa [hrm1_eq] at this
          exact ⟨(hpair_c (lbl r)).trans (hI1 r).1, fun c hc => (hpair_c c).trans ((hI1 r).2 c hc)⟩
      · have hlbl : oeStep t lbl r = lbl r := by simp [oeStep, h1, h2]
        rw [hlbl]
        exact ⟨(hunpaired_eq r h1 h2 (lbl r)).trans (hI1 r).1,
               fun c hc => (hunpaired_eq r h1 h2 c).trans ((hI1 r).2 c hc)⟩
  · intro h i hhi hlbl_lt
    by_cases hsame : h.val % 2 = t % 2 ∧ i.val = h.val + 1
    · have hi_lt : h.val + 1 < n := by omega
      have hi_eq : i = ⟨h.val + 1, hi_lt⟩ := Fin.ext hsame.2
      subst hi_eq
      by_cases hgt : lbl ⟨h.val + 1, hi_lt⟩ < lbl h
      · have hlbl_h : oeStep t lbl h = lbl ⟨h.val + 1, hi_lt⟩ := by
          simp [oeStep, hsame.1, hi_lt, min_eq_right (le_of_lt hgt)]
        rw [hlbl_h]
        have hp := (hpair_lt h hsame.1 hi_lt (lbl ⟨h.val + 1, hi_lt⟩) hgt).2
        rw [hp]
        split_ifs with h0
        · exact h0
        · have h1 : N h (lbl ⟨h.val + 1, hi_lt⟩) = 1 :=
            (zmod2_cases (N h (lbl ⟨h.val + 1, hi_lt⟩))).resolve_left h0
          rw [h1, (hI1 ⟨h.val + 1, hi_lt⟩).1, zmod2_add_self]
      · have hlbl_h : oeStep t lbl h = lbl h := by
          simp [oeStep, hsame.1, hi_lt, min_eq_left (not_lt.mp hgt)]
        have hlbl_i : oeStep t lbl ⟨h.val + 1, hi_lt⟩ = lbl ⟨h.val + 1, hi_lt⟩ := by
          have hne : ¬((h.val + 1) % 2 = t % 2 ∧ h.val + 1 + 1 < n) := by omega
          have hpos : 0 < h.val + 1 ∧ (h.val + 1 - 1) % 2 = t % 2 := by omega
          simp [oeStep, hne, hpos, max_eq_right (not_lt.mp hgt)]
        rw [hlbl_h, hlbl_i] at hlbl_lt
        rw [hlbl_h]; have hp := (hpair_ge h hsame.1 hi_lt (lbl h) hgt).2; rw [hp]
        exact hI2 h ⟨h.val + 1, hi_lt⟩ (by show h.val < h.val + 1; omega) hlbl_lt
    · have hsrc : ∃ h0 : Fin n, oeStep t lbl h = lbl h0 ∧
          ((h.val % 2 = t % 2 ∧ h.val + 1 < n ∧ (h0 = h ∨ h0.val = h.val + 1)) ∨
           (0 < h.val ∧ (h.val - 1) % 2 = t % 2 ∧ (h0 = h ∨ h0.val = h.val - 1)) ∨
           h0 = h) := by
        simp only [oeStep]
        split_ifs with h1 h2
        · rcases le_total (lbl h) (lbl ⟨h.val + 1, h1.2⟩) with hle | hle
          · exact ⟨h, min_eq_left hle, Or.inl ⟨h1.1, h1.2, Or.inl rfl⟩⟩
          · exact ⟨⟨h.val + 1, h1.2⟩, min_eq_right hle, Or.inl ⟨h1.1, h1.2, Or.inr rfl⟩⟩
        · rcases le_total (lbl ⟨h.val - 1, by omega⟩) (lbl h) with hle | hle
          · exact ⟨h, max_eq_right hle, Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)⟩
          · exact ⟨⟨h.val - 1, by omega⟩, max_eq_left hle, Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩)⟩
        · exact ⟨h, rfl, Or.inr (Or.inr rfl)⟩
      rcases hsrc with ⟨h0, hh0, hcase⟩
      rw [hh0] at hlbl_lt ⊢
      by_cases hi1 : i.val % 2 = t % 2 ∧ i.val + 1 < n
      · let ip1 : Fin n := ⟨i.val + 1, hi1.2⟩
        have hlt_i : h0 < i := by
          change h0.val < i.val; change h.val < i.val at hhi
          rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
        by_cases hgt : lbl ip1 < lbl i
        · have hlbl_i : oeStep t lbl i = lbl ip1 := by
            simp [oeStep, hi1.1, hi1.2, ip1, min_eq_right (le_of_lt hgt)]
          rw [hlbl_i] at hlbl_lt
          have hp := (hpair_lt i hi1.1 hi1.2 (lbl h0) hgt).1; rw [hp]
          exact hI2 h0 ip1 (lt_trans hlt_i (by show i.val < i.val + 1; omega)) hlbl_lt
        · have hlbl_i : oeStep t lbl i = lbl i := by
            simp [oeStep, hi1.1, hi1.2, ip1, min_eq_left (not_lt.mp hgt)]
          rw [hlbl_i] at hlbl_lt
          have hp := (hpair_ge i hi1.1 hi1.2 (lbl h0) hgt).1; rw [hp]
          exact hI2 h0 i hlt_i hlbl_lt
      · by_cases hi2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
        · let im1 : Fin n := ⟨i.val - 1, by omega⟩
          have him1_lt : im1.val + 1 < n := by dsimp [im1]; omega
          have him1_eq : (⟨im1.val + 1, him1_lt⟩ : Fin n) = i := Fin.ext (by dsimp [im1]; omega)
          have hlt_im1 : h0 < im1 := by
            change h0.val < i.val - 1; change h.val < i.val at hhi
            rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
          have hlt_i : h0 < i := lt_trans hlt_im1 (by show i.val - 1 < i.val; omega)
          by_cases hgt : lbl i < lbl im1
          · have hlbl_i : oeStep t lbl i = lbl im1 := by
              simp [oeStep, hi1, hi2, im1, max_eq_left (le_of_lt hgt)]
            rw [hlbl_i] at hlbl_lt
            have hgt' : lbl ⟨im1.val + 1, him1_lt⟩ < lbl im1 := by rwa [him1_eq]
            have hp2 := (hpair_lt im1 hi2.2 him1_lt (lbl h0) hgt').2
            rw [him1_eq] at hp2
            rw [hp2]
            have hNim1 : N im1 (lbl h0) = 0 := hI2 h0 im1 hlt_im1 hlbl_lt
            split_ifs
            · exact hNim1
            · rw [hNim1, zero_add]
              rcases lt_trichotomy (lbl h0) (lbl i) with hlt' | heq' | hgt'
              · exact hI2 h0 i hlt_i hlt'
              · exact absurd (hinj heq') (ne_of_lt hlt_i)
              · exact (hI1 i).2 (lbl h0) hgt'
          · have hlbl_i : oeStep t lbl i = lbl i := by
              simp [oeStep, hi1, hi2, im1, max_eq_right (not_lt.mp hgt)]
            rw [hlbl_i] at hlbl_lt
            have hle' : ¬lbl ⟨im1.val + 1, him1_lt⟩ < lbl im1 := by rwa [him1_eq]
            have hp2 := (hpair_ge im1 hi2.2 him1_lt (lbl h0) hle').2
            rw [him1_eq] at hp2
            rw [hp2]
            exact hI2 h0 i hlt_i hlbl_lt
        · have hlbl_i : oeStep t lbl i = lbl i := by simp [oeStep, hi1, hi2]
          rw [hlbl_i] at hlbl_lt
          have hlt_i : h0 < i := by
            change h0.val < i.val; change h.val < i.val at hhi
            rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
          rw [hunpaired_eq i hi1 hi2 (lbl h0)]
          exact hI2 h0 i hlt_i hlbl_lt

private lemma phase2_exists {n : ℕ} (N0 : Matrix (Fin n) (Fin n) (ZMod 2))
    (hNW : ∀ i : Fin n, N0 i ⟨n - 1 - i.val, by omega⟩ = 1 ∧
      ∀ c : Fin n, n - 1 - i.val < c.val → N0 i c = 0) :
    ∃ layers : List (List (Fin n × Fin n)),
      layers.length = 3 * n ∧
      (∀ L ∈ layers, ValidLayer L) ∧
      layers.foldl (fun cur L => layerMat L * cur) N0 = 1 := by
  let rev : Equiv.Perm (Fin n) := Equiv.mk
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => Fin.ext (by dsimp; omega))
    (fun k => Fin.ext (by dsimp; omega))
  suffices ∀ k : ℕ, ∃ layers : List (List (Fin n × Fin n)),
      layers.length = 3 * k ∧
      (∀ L ∈ layers, ValidLayer L) ∧
      (∀ i : Fin n,
        (layers.foldl (fun cur L => layerMat L * cur) N0) i (oeSort k (rev : Fin n → Fin n) i) = 1 ∧
        ∀ c : Fin n, oeSort k (rev : Fin n → Fin n) i < c →
          (layers.foldl (fun cur L => layerMat L * cur) N0) i c = 0) ∧
      (∀ h i : Fin n, h < i →
        oeSort k (rev : Fin n → Fin n) h < oeSort k (rev : Fin n → Fin n) i →
        (layers.foldl (fun cur L => layerMat L * cur) N0) i (oeSort k (rev : Fin n → Fin n) h) = 0) by
    rcases this n with ⟨layers, hlen, hval, hI1, hI2⟩
    refine ⟨layers, hlen, hval, ?_⟩
    set N' := layers.foldl (fun cur L => layerMat L * cur) N0
    have hsort : oeSort n (rev : Fin n → Fin n) = id := oeSort_perm_eq_id rev
    ext i j
    rw [Matrix.one_apply]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [ite_eq_right (ne_of_gt hlt)]
      have := hI2 j i hlt (by rw [hsort]; exact hlt)
      simpa [hsort] using this
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have := (hI1 j).1
      simpa [hsort] using this
    · rw [ite_eq_right (ne_of_lt hgt)]
      have := (hI1 i).2 j (by rw [hsort]; exact hgt)
      simpa [hsort] using this
  intro k
  induction k with
  | zero =>
    refine ⟨[], rfl, by simp, ?_, ?_⟩
    · intro i
      exact ⟨(hNW i).1, fun c hc => (hNW i).2 c hc⟩
    · intro h i hhi hlt
      exfalso
      change n - 1 - h.val < n - 1 - i.val at hlt
      change h.val < i.val at hhi
      omega
  | succ t ih =>
    rcases ih with ⟨layers, hlen, hval, hI1, hI2⟩
    set N := layers.foldl (fun cur L => layerMat L * cur) N0
    set lbl := oeSort t (rev : Fin n → Fin n)
    have hinj : Function.Injective lbl := (oeSort_bijective t rev.bijective).1
    set g := phase2Step t N lbl
    have hstep := phase2Step_preserves t N lbl hinj hI1 hI2
    refine ⟨layers ++ [g.1, g.2.1, g.2.2], by simp [hlen]; omega, ?_, ?_, ?_⟩
    · intro L hL
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with hL | rfl | rfl | rfl
      · exact hval L hL
      · exact hstep.1
      · exact hstep.2.1
      · exact hstep.2.2.1
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep.2.2.2.1
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep.2.2.2.2

private lemma foldl_mul_right {n : ℕ} (layers : List (List (Fin n × Fin n)))
    (A W : Matrix (Fin n) (Fin n) (ZMod 2)) :
    layers.foldl (fun cur L => layerMat L * cur) (A * W) =
      layers.foldl (fun cur L => layerMat L * cur) A * W := by
  induction layers generalizing A with
  | nil => rfl
  | cons L Ls ih =>
    simp only [List.foldl_cons]
    rw [← Matrix.mul_assoc, ih (layerMat L * A)]

private lemma nw_diag_one_of_det_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdet : N.det ≠ 0)
    (hzero : ∀ i c : Fin n, n - 1 - i.val < c.val → N i c = 0) :
    ∀ i : Fin n, N i ⟨n - 1 - i.val, by omega⟩ = 1 := by
  let rev : Equiv.Perm (Fin n) := Equiv.mk
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => Fin.ext (by dsimp; omega))
    (fun k => Fin.ext (by dsimp; omega))
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := N.submatrix id rev
  have hM_det : M.det ≠ 0 := by
    have hperm : M = N * Matrix.of (fun r c => if r = rev c then (1 : ZMod 2) else 0) := by
      ext r c
      rw [Matrix.mul_apply, Finset.sum_eq_single (rev c)]
      · simp [M]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_det : (Matrix.of (fun r c : Fin n => if r = rev c then (1 : ZMod 2) else 0)).det ≠ 0 := by
      have hP_sq : Matrix.of (fun r c : Fin n => if r = rev c then (1 : ZMod 2) else 0) *
          Matrix.of (fun r c : Fin n => if r = rev c then (1 : ZMod 2) else 0) = 1 := by
        ext r c
        rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (rev c)]
        · have hrev : rev (rev c) = c := rev.left_inv c
          by_cases hrc : r = c
          · subst hrc; simp [hrev]
          · have hne : r ≠ rev (rev c) := by rwa [hrev]
            simp [hrc, hne]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro h0
      have h1 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)).det = 0 := by
        rw [← hP_sq, Matrix.det_mul, h0, zero_mul]
      rw [Matrix.det_one] at h1
      exact one_ne_zero h1
    rw [hperm, Matrix.det_mul]
    exact mul_ne_zero hdet hP_det
  have hM_upper : M.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    exact hzero i (rev j) (by dsimp [rev]; change j.val < i.val at hij; omega)
  have hM_prod : M.det = ∏ i : Fin n, M i i := Matrix.det_of_isUpperTriangular hM_upper
  intro i
  have hne : M i i ≠ 0 := by
    intro h0
    apply hM_det
    rw [hM_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  exact (zmod2_cases (M i i)).resolve_left hne

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ U hdet
  rcases exists_upper_nw_decomp U hdet with ⟨A0, W, π, hAW, hW, hA0⟩
  rcases phase1_exists A0 π hA0 with ⟨ls1, hlen1, hval1, hA1⟩
  set A1 := ls1.foldl (fun cur L => layerMat L * cur) A0
  set N0 := ls1.foldl (fun cur L => layerMat L * cur) U
  have hN0_eq : N0 = A1 * W := by
    change ls1.foldl (fun cur L => layerMat L * cur) U = A1 * W
    rw [← hAW, foldl_mul_right]
  have hN0_zero : ∀ i c : Fin n, n - 1 - i.val < c.val → N0 i c = 0 := by
    intro i c hc
    rw [hN0_eq, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k i with hlt | hge
    · rw [hA1 k i hlt, zero_mul]
    · have hc' : n - 1 - k.val < c.val := by
        change i.val ≤ k.val at hge; omega
      rw [(hW k).2 c hc', mul_zero]
  have hN0_det : N0.det ≠ 0 := by
    have hfold_det : ∀ (ls : List (List (Fin n × Fin n))) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
        (∀ L ∈ ls, ValidLayer L) → M.det ≠ 0 →
        (ls.foldl (fun cur L => layerMat L * cur) M).det ≠ 0 := by
      intro ls
      induction ls with
      | nil => intro M _ hM; exact hM
      | cons L rest ih =>
        intro M hval hM
        simp only [List.foldl_cons]
        apply ih (layerMat L * M) (fun X hX => hval X (by simp [hX]))
        rw [Matrix.det_mul]
        exact mul_ne_zero (layerMat_det_ne_zero (hval L (by simp))) hM
    exact hfold_det ls1 U hval1 hdet
  have hN0_nw : ∀ i : Fin n, N0 i ⟨n - 1 - i.val, by omega⟩ = 1 ∧
      ∀ c : Fin n, n - 1 - i.val < c.val → N0 i c = 0 :=
    fun i => ⟨nw_diag_one_of_det_ne_zero N0 hN0_det hN0_zero i, hN0_zero i⟩
  rcases phase2_exists N0 hN0_nw with ⟨ls2, hlen2, hval2, hfold2⟩
  let allLayers := ls1 ++ ls2
  have hall_val : ∀ L ∈ allLayers, ValidLayer L := by
    intro L hL
    rcases List.mem_append.mp hL with h1 | h2
    · exact hval1 L h1
    · exact hval2 L h2
  have hall_fold : allLayers.foldl (fun cur L => layerMat L * cur) U = 1 := by
    rw [List.foldl_append]; exact hfold2
  refine ⟨allLayers.reverse, ?_, ?_, ?_⟩
  · simp only [allLayers, List.length_reverse, List.length_append, hlen1, hlen2]
    omega
  · intro L hL
    exact hall_val L (List.mem_reverse.mp hL)
  · exact foldl_reverse_eq allLayers hall_val U hall_fold
