import Target
import Mathlib

namespace CompleteGraphColors

def PairColor {V : Type} (c : V → V → Bool) (s : Finset V) (color : Bool) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a b = color

def Bounded {V : Type} (c : V → V → Bool) (k : ℕ) : Prop :=
  ∀ (s : Finset V) (color : Bool), PairColor c s color → s.card ≤ k

def pentagon (a b : Fin 5) : Bool := decide (a - b = 1 ∨ b - a = 1)

private theorem pentagonBound :
    ∀ (s : Finset (Fin 5)) (color : Bool),
      (∀ a : Fin 5, a ∈ s → ∀ b : Fin 5, b ∈ s → a ≠ b → pentagon a b = color) →
      s.card ≤ 2 := by
  decide +kernel

def colorThirteen (a b : Fin 13) : Bool :=
  decide (((a-b).val % 13) ∈ ([1, 3, 4, 9, 10, 12] : List ℕ))

private theorem noFourThirteen :
    ∀ (a b c d : Fin 13) (color : Bool),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      colorThirteen a b = color → colorThirteen a c = color →
      colorThirteen a d = color → colorThirteen b c = color →
      colorThirteen b d = color → colorThirteen c d = color → False := by
  decide +kernel

private theorem thirteenBound : Bounded colorThirteen 3 := by
  intro s color h
  by_contra! hcard
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    Finset.three_lt_card.mp hcard
  exact noFourThirteen a b c d color hab hac had hbc hbd hcd
    (h a ha b hb hab) (h a ha c hc hac) (h a ha d hd had)
    (h b hb c hc hbc) (h b hb d hd hbd) (h c hc d hd hcd)

private theorem bound_pullback {A B : Type} (f : A ↪ B) {color : B → B → Bool}
    {k : ℕ} (hb : Bounded color k) : Bounded (fun x y => color (f x) (f y)) k := by
  intro s col h
  have hw : PairColor color (s.map f) col := by
    intro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
    exact h a ha' b hb' (fun he => hab (congrArg f he))
  simpa only [Finset.card_map] using hb (s.map f) col hw

def blockColor {sizes : Fin 5 → ℕ}
    (base : ∀ j, Fin (sizes j) → Fin (sizes j) → Bool)
    (a b : (j : Fin 5) × Fin (sizes j)) : Bool :=
  if h : a.1 = b.1 then
    base a.1 a.2 (h.symm ▸ b.2)
  else pentagon a.1 b.1

private theorem blockBound {sizes limits : Fin 5 → ℕ}
    (base : ∀ j, Fin (sizes j) → Fin (sizes j) → Bool)
    (hbs : ∀ j, Bounded (base j) (limits j))
    (k : ℕ) (hi : ∀ j, limits j ≤ k)
    (hij : ∀ i j, i ≠ j → limits i + limits j ≤ k) :
    Bounded (blockColor base) k := by
  classical
  intro s col h
  let groups := s.image Sigma.fst
  have groupsMono : PairColor pentagon groups col := by
    intro i hi' j hj' hn
    obtain ⟨⟨i', a⟩, ha, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨⟨j', b⟩, hb, rfl⟩ := Finset.mem_image.mp hj'
    have hs := h _ ha _ hb (fun he => hn (congrArg Sigma.fst he))
    simpa only [blockColor, dite_eq_right hn] using hs
  have groupsCard : groups.card ≤ 2 := pentagonBound _ _ groupsMono
  let getBlock (j : Fin 5) : Finset (Fin (sizes j)) :=
    Finset.univ.filter (fun a => (⟨j,a⟩ : (i : Fin 5) × Fin (sizes i)) ∈ s)
  have blockCard (j : Fin 5) : (getBlock j).card ≤ limits j := by
    apply hbs j _ col
    intro a ha b hb hne
    have hneq : (⟨j,a⟩ : (i : Fin 5) × Fin (sizes i)) ≠ ⟨j,b⟩ := by
      simpa
    have he := h _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 hneq
    simpa [blockColor] using he
  have eqsum : s.card = ∑ i ∈ groups, (getBlock i).card := by
    symm
    calc
      _ = ∑ i ∈ groups, (s.filter (fun a => a.1 = i)).card := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.card_bij (fun a _ => ⟨i,a⟩)
        · intro a ha
          simp [getBlock] at ha
          simp [ha]
        · intro a _ b _ h
          simpa using h
        · rintro ⟨j,b⟩ hb
          obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hb
          exact ⟨b, by simp [getBlock, hm], rfl⟩
      _ = _ := by
        rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem]
        intro a ha
        exact Finset.mem_image_of_mem _ ha
  rw [eqsum]
  apply (Finset.sum_le_sum (fun i _ => blockCard i)).trans
  interval_cases hp : groups.card
  · simp [Finset.card_eq_zero.mp hp]
  · obtain ⟨i, he⟩ := Finset.card_eq_one.mp hp
    simpa [he] using hi i
  · obtain ⟨i, j, hne, he⟩ := Finset.card_eq_two.mp hp
    simp [he, hne, hij i j hne]

private theorem blockColorSymm {sizes : Fin 5 → ℕ}
    (base : ∀ j, Fin (sizes j) → Fin (sizes j) → Bool)
    (hs : ∀ j a b, base j a b = base j b a)
    (x y : (i : Fin 5) × Fin (sizes i)) : blockColor base x y = blockColor base y x := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simpa [blockColor] using hs i a b
  · simp [blockColor, pentagon, hij, Ne.symm hij, or_comm]

def capacity (k : ℕ) : ℕ := k * (k + 1) - 1

theorem completeColorCapacity (k : ℕ) (positive : 0 < k) :
    ∃ c : Fin (capacity k) → Fin (capacity k) → Bool,
      (∀ i j, c i j = c j i) ∧ Bounded c k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ 3
    · interval_cases k
      · exact ⟨fun _ _ => false, fun _ _ => rfl, fun s _ _ => (Finset.card_le_univ s).trans (by decide)⟩
      · exact ⟨pentagon, by intro a b; simp [pentagon, or_comm], pentagonBound⟩
      · let emb := Fin.castLEEmb (by decide : capacity 3 ≤ 13)
        have symm13 : ∀ a b, colorThirteen a b = colorThirteen b a := by decide
        exact ⟨_, fun i j => symm13 (emb i) (emb j), bound_pullback emb thirteenBound⟩
    · let a := k / 2
      let b := k % 2
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hb : b ≤ 1 := by dsimp [b]; omega
      have hsplit : k = 2 * a + b := by dsimp [a,b]; omega
      have ha_lt : a < k := by omega
      have hab_lt : a + b < k := by omega
      let limits (i : Fin 5) := if i = 0 then a + b else a
      let sizes (i : Fin 5) := capacity (limits i)
      have hLimits (i : Fin 5) : 0 < limits i ∧ limits i < k := by
        by_cases hi : i = 0 <;> simp [limits, hi] <;> omega
      choose base hSymm hBase using fun i : Fin 5 => ih (limits i) (hLimits i).2 (hLimits i).1
      have hEach : ∀ i, limits i ≤ k := fun i => (hLimits i).2.le
      have hPair (i j : Fin 5) (hne : i ≠ j) : limits i + limits j ≤ k := by
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [limits, hi, hj] at * <;> omega
      have hSize : Fintype.card ((i : Fin 5) × Fin (sizes i)) =
          capacity (a+b) + 4 * capacity a := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin, sizes, limits]
        rw [Fin.sum_univ_succ]
        simp
      have hFit : capacity k ≤ capacity (a+b) + 4 * capacity a := by
        have hnow : a * (a + 1) ≥ 1 := by nlinarith
        have hnew : (a+b) * (a+b+1) ≥ 1 := by nlinarith
        have hk : k * (k+1) ≥ 1 := by nlinarith
        unfold capacity
        have hk' : k * (k+1) = (2*a+b) * ((2*a+b)+1) := congrArg (fun q => q * (q+1)) hsplit
        have hpoly : (2*a+b) * ((2*a+b)+1) + 4 ≤ (a+b) * (a+b+1) + 4 * (a * (a+1)) := by
          have hm := Nat.mul_le_mul_left a ha
          interval_cases b <;> nlinarith
        omega
      let mapped := (Fin.castLEEmb (hSize ▸ hFit)).trans
        (Fintype.equivFin ((i : Fin 5) × Fin (sizes i))).symm.toEmbedding
      exact ⟨_, fun i j => blockColorSymm base hSymm (mapped i) (mapped j),
        bound_pullback mapped (blockBound base hBase k hEach hPair)⟩

private theorem capacity_threshold (n : ℕ) (hn : 0 < n) :
    ∃ k, 0 < k ∧ n ≤ capacity k ∧ (k-1) * k ≤ n := by
  have existsEnough : ∃ k, 0 < k ∧ n ≤ capacity k := by
    refine ⟨n, hn, ?_⟩
    have h := Nat.mul_le_mul_right (n+1) (show 1 ≤ n by omega)
    unfold capacity
    omega
  let k := Nat.find existsEnough
  have hk : 0 < k ∧ n ≤ capacity k := Nat.find_spec existsEnough
  refine ⟨k, hk.1, hk.2, ?_⟩
  by_cases h : k = 1
  · simp [h]
  · by_contra! hlt
    have hc : n ≤ capacity (k-1) := by
      unfold capacity
      rw [show k - 1 + 1 = k by omega]
      omega
    have hmin := Nat.find_min' existsEnough (m := k-1) ⟨by omega, hc⟩
    change k ≤ k-1 at hmin
    omega

theorem completeGraphCase (m : ℕ) (hm : 0 < m)
    (E : Finset (Fin (2*m-1) × Fin (2*m-1)))
    (oriented : ∀ e ∈ E, e.1 < e.2)
    (complete : ∀ a b, a < b → (a,b) ∈ E) :
    ∃ c : Fin (2*m-1) × Fin (2*m-1) → Bool,
      ∀ S : Finset (Fin (2*m-1)), m ≤ (edgesInside E S).card →
        ∃ e ∈ edgesInside E S, ∃ f ∈ edgesInside E S, c e ≠ c f := by
  obtain ⟨k, hk, hFit, hsize⟩ := capacity_threshold (2*m-1) (by omega)
  obtain ⟨c, hSymm, hc⟩ := completeColorCapacity k hk
  let emb := Fin.castLEEmb hFit
  let col (a b : Fin (2*m-1)) := c (emb a) (emb b)
  have hBound : Bounded col k := bound_pullback emb hc
  refine ⟨fun e => col e.1 e.2, ?_⟩
  intro S threshold
  by_contra! hNo
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (edgesInside E S).card by omega)
  have same (f : Fin (2*m-1) × Fin (2*m-1)) (hf : f ∈ edgesInside E S) :
      col f.1 f.2 = col e.1 e.2 := hNo f hf e he
  have mono : PairColor col S (col e.1 e.2) := by
    intro a ha b hb hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact same (a,b) (Finset.mem_filter.mpr ⟨complete a b hab, ha, hb⟩)
    · exact (hSymm (emb a) (emb b)).trans
        (same (b,a) (Finset.mem_filter.mpr ⟨complete b a hba, hb, ha⟩))
  have hS : S.card ≤ k := hBound S _ mono
  have eqEdges : edgesInside E S = (S ×ˢ S).filter (fun e => e.1 < e.2) := by
    ext e
    simp only [edgesInside, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨h.2, oriented e h.1⟩, fun h => ⟨complete _ _ h.2, h.1⟩⟩
  rw [eqEdges, Finset.card_product_filter_lt] at threshold
  have tooMany : m ≤ k.choose 2 := threshold.trans (Nat.choose_le_choose 2 hS)
  rw [Nat.choose_two_right, Nat.mul_comm k (k-1)] at tooMany
  omega

end CompleteGraphColors

#print axioms CompleteGraphColors.blockBound
#print axioms CompleteGraphColors.completeColorCapacity
#print axioms CompleteGraphColors.completeGraphCase
