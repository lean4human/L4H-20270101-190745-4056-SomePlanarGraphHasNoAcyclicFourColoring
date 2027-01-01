import Target

def octa : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u : ℕ) % 3 ≠ (v : ℕ) % 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel octa.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u : ℕ) % 3 ≠ (v : ℕ) % 3))

def opp (u : Fin 6) : Fin 6 := ⟨(u.val + 3) % 6, Nat.mod_lt _ (by decide)⟩

lemma opp_opp (u : Fin 6) : opp (opp u) = u := by
  fin_cases u <;> decide

lemma opp_ne (u : Fin 6) : opp u ≠ u := by
  fin_cases u <;> decide

lemma opp_mod (u : Fin 6) : (opp u : ℕ) % 3 = (u : ℕ) % 3 := by
  fin_cases u <;> decide

lemma eq_opp_of_not_adj {u v : Fin 6} (hne : u ≠ v) (h : ¬ octa.Adj u v) : v = opp u := by
  have hm : (u : ℕ) % 3 = (v : ℕ) % 3 := by
    by_contra hne'
    exact h ⟨hne, hne'⟩
  fin_cases u <;> fin_cases v <;> simp_all [opp]

lemma adj_of_ne_opp {u v : Fin 6} (h1 : u ≠ v) (h2 : v ≠ opp u) : octa.Adj u v := by
  by_contra h
  exact h2 (eq_opp_of_not_adj h1 h)

lemma fiber_card_le_two (c : Fin 6 → ℕ)
    (hp : ∀ u v, octa.Adj u v → c u ≠ c v) (k : ℕ) :
    (Finset.univ.filter (fun v : Fin 6 => c v = k)).card ≤ 2 := by
  set s := Finset.univ.filter (fun v : Fin 6 => c v = k)
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu⟩ := hs
    have hsub : s ⊆ Finset.univ.filter (fun v : Fin 6 => (v : ℕ) % 3 = (u : ℕ) % 3) := by
      intro v hv
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
      by_cases hvu : v = u
      · simp [hvu]
      · have hnadj : ¬ octa.Adj u v := fun hadj => hp u v hadj (hu.trans hv.symm)
        have : v = opp u := eq_opp_of_not_adj (Ne.symm hvu) hnadj
        simp [this, opp_mod]
    have hcard : (Finset.univ.filter (fun v : Fin 6 => (v : ℕ) % 3 = (u : ℕ) % 3)).card = 2 := by
      fin_cases u <;> decide
    exact (Finset.card_le_card hsub).trans_eq hcard
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

lemma sum_fiber (c : Fin 6 → ℕ) (hc : ∀ v, c v < 4) :
    ∑ k ∈ Finset.range 4, (Finset.univ.filter (fun v : Fin 6 => c v = k)).card = 6 := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 6)))
    (t := Finset.range 4) (f := c) (fun v _ => Finset.mem_range.mpr (hc v))
  simpa using this.symm

lemma exists_two_double_colors (c : Fin 6 → ℕ) (hc : ∀ v, c v < 4)
    (hle : ∀ k, (Finset.univ.filter (fun v : Fin 6 => c v = k)).card ≤ 2) :
    ∃ i j : ℕ, i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (Finset.univ.filter (fun v : Fin 6 => c v = i)).card = 2 ∧
      (Finset.univ.filter (fun v : Fin 6 => c v = j)).card = 2 := by
  let f := fun k => (Finset.univ.filter (fun v : Fin 6 => c v = k)).card
  let big := (Finset.range 4).filter (fun k => 2 ≤ f k)
  have hsum : ∑ k ∈ Finset.range 4, f k = 6 := sum_fiber c hc
  have hbound : ∀ k ∈ Finset.range 4, f k ≤ 1 + (if 2 ≤ f k then 1 else 0) := by
    intro k _
    have := hle k
    split_ifs <;> omega
  have hsumle : ∑ k ∈ Finset.range 4, f k ≤ ∑ k ∈ Finset.range 4, (1 + if 2 ≤ f k then 1 else 0) :=
    Finset.sum_le_sum hbound
  have hsimp : ∑ k ∈ Finset.range 4, (1 + if 2 ≤ f k then 1 else 0) = 4 + big.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    simp [big, Finset.sum_boole]
  have hbig : 2 ≤ big.card := by
    by_contra hlt
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < big.card)
  refine ⟨i, j, ?_, ?_, hij, ?_, ?_⟩
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  · have h2 := (Finset.mem_filter.mp hi).2
    have h3 := hle i
    change 2 ≤ f i at h2
    change f i ≤ 2 at h3
    exact le_antisymm h3 h2
  · have h2 := (Finset.mem_filter.mp hj).2
    have h3 := hle j
    change 2 ≤ f j at h2
    change f j ≤ 2 at h3
    exact le_antisymm h3 h2

lemma pair_eq_opp {c : Fin 6 → ℕ}
    (hp : ∀ u v, octa.Adj u v → c u ≠ c v) {k : ℕ}
    (hk : (Finset.univ.filter (fun v : Fin 6 => c v = k)).card = 2) :
    ∃ a : Fin 6, c a = k ∧ c (opp a) = k ∧
      ∀ v, c v = k → v = a ∨ v = opp a := by
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hk
  have hx : c x = k := by
    have : x ∈ Finset.univ.filter (fun v : Fin 6 => c v = k) := by simp [hs]
    simpa using this
  have hy : c y = k := by
    have : y ∈ Finset.univ.filter (fun v : Fin 6 => c v = k) := by simp [hs]
    simpa using this
  have hyopp : y = opp x := by
    have hxopp : x = opp y := by
      apply eq_opp_of_not_adj hxy.symm
      intro hadj
      exact hp y x hadj (hy.trans hx.symm)
    have := congrArg opp hxopp
    simpa [opp_opp] using this.symm
  refine ⟨x, hx, ?_, ?_⟩
  · simpa [hyopp] using hy
  · intro v hv
    have : v ∈ ({x, y} : Finset (Fin 6)) := by
      rw [← hs]
      simp [hv]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hyopp)

lemma mem_pair_of_color {c : Fin 6 → ℕ} {a : Fin 6} {k : ℕ}
    (ha : c a = k) (hoa : c (opp a) = k) (hall : ∀ v, c v = k → v = a ∨ v = opp a)
    {v : Fin 6} : c v = k ↔ v = a ∨ v = opp a := by
  constructor
  · exact hall v
  · intro h
    rcases h with h | h
    · simp [h, ha]
    · simp [h, hoa]

lemma octa_not_palette : ¬ palette46940 octa 4 := by
  rintro ⟨c, hc, hproper, hacyc⟩
  have hle := fiber_card_le_two c hproper
  obtain ⟨i, j, hi, hj, hij, hci, hcj⟩ := exists_two_double_colors c hc hle
  obtain ⟨a, ha, hoa, halla⟩ := pair_eq_opp hproper hci
  obtain ⟨b, hb, hob, hallb⟩ := pair_eq_opp hproper hcj
  have hab : a ≠ b := by
    intro h; subst h; exact hij (ha.symm.trans hb)
  have habo : a ≠ opp b := by
    intro h
    have : c a = j := by simpa [h] using hob
    exact hij (ha.symm.trans this)
  have haob : opp a ≠ b := by
    intro h
    have : c (opp a) = j := by simpa [h] using hb
    exact hij (hoa.symm.trans this)
  have haobo : opp a ≠ opp b := by
    intro h
    have : a = b := by simpa [opp_opp] using congrArg opp h
    exact hab this
  have hbo : b ≠ opp b := (opp_ne b).symm
  have hao : a ≠ opp a := (opp_ne a).symm
  let S : Set (Fin 6) := {v | c v = i ∨ c v = j}
  have haS : a ∈ S := Or.inl ha
  have hbS : b ∈ S := Or.inr hb
  have hoaS : opp a ∈ S := Or.inl hoa
  have hobS : opp b ∈ S := Or.inr hob
  let A : S := ⟨a, haS⟩
  let B : S := ⟨b, hbS⟩
  let A' : S := ⟨opp a, hoaS⟩
  let B' : S := ⟨opp b, hobS⟩
  have eAB : (octa.induce S).Adj A B := by
    change octa.Adj a b
    exact adj_of_ne_opp hab haob.symm
  have eBA' : (octa.induce S).Adj B A' := by
    change octa.Adj b (opp a)
    apply adj_of_ne_opp haob.symm
    intro h
    have : a = b := by
      have := congrArg opp h
      simpa [opp_opp] using this
    exact hab this
  have eA'B' : (octa.induce S).Adj A' B' := by
    change octa.Adj (opp a) (opp b)
    apply adj_of_ne_opp haobo
    intro h
    have : opp a = b := by simpa [opp_opp] using (congrArg opp h).symm
    exact haob this
  have eB'A : (octa.induce S).Adj B' A := by
    change octa.Adj (opp b) a
    by_contra h
    have hopp : a = opp (opp b) := eq_opp_of_not_adj habo.symm h
    exact hab (by simpa [opp_opp] using hopp)
  let p : (octa.induce S).Walk B A :=
    SimpleGraph.Walk.cons eBA' (SimpleGraph.Walk.cons eA'B' (SimpleGraph.Walk.cons eB'A SimpleGraph.Walk.nil))
  have hsupp : p.support = [B, A', B', A] := by
    simp [p]
  have hpath : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hsupp]
    simp [A, B, A', B', Subtype.ext_iff]
    repeat (first | constructor | assumption | exact Ne.symm hab | exact Ne.symm habo | exact Ne.symm haob | exact Ne.symm haobo | exact hbo | exact hao | exact opp_ne a | exact opp_ne b | exact habo.symm | exact haob.symm | exact hab.symm)
  have hedges : p.edges = [s(B, A'), s(A', B'), s(B', A)] := by
    simp [p]
  have hedge : s(A, B) ∉ p.edges := by
    rw [hedges]
    simp [Sym2.eq_iff, A, B, A', B', Subtype.ext_iff]
    aesop
  have hcyc : (SimpleGraph.Walk.cons eAB p).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p eAB).mpr ⟨hpath, hedge⟩
  exact (hacyc i j) _ hcyc
