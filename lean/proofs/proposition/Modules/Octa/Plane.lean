import Octa.Color

def pt : Fin 6 → ℝ × ℝ := fun v =>
  match v.val with
  | 0 => (0, 6)
  | 1 => (-6, -4)
  | 2 => (6, -4)
  | 3 => (0, -2)
  | 4 => (2, 1)
  | _ => (-2, 1)

def arc (u v : Fin 6) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * (pt u).1 + t * (pt v).1, (1 - t) * (pt u).2 + t * (pt v).2)

lemma pt_inj : Function.Injective pt := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp [pt] at h ⊢ <;> norm_num at h

lemma arc_cont (u v : Fin 6) : ContinuousOn (arc u v) (Set.Icc 0 1) := by
  apply Continuous.continuousOn
  unfold arc
  fun_prop

lemma pt_ne_of_adj {u v : Fin 6} (h : octa.Adj u v) : pt u ≠ pt v := by
  intro he
  exact h.1 (pt_inj he)

lemma arc_inj {u v : Fin 6} (h : octa.Adj u v) : Set.InjOn (arc u v) (Set.Icc 0 1) := by
  intro s _ t _ he
  have hne : pt u ≠ pt v := pt_ne_of_adj h
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  by_cases hx0 : (pt v).1 = (pt u).1
  · have hy0 : (pt v).2 ≠ (pt u).2 := by
      intro hyeq
      apply hne
      exact Prod.ext hx0.symm hyeq.symm
    have : (s - t) * ((pt v).2 - (pt u).2) = 0 := by linarith
    have : s - t = 0 := by
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy0)
    linarith
  · have : (s - t) * ((pt v).1 - (pt u).1) = 0 := by linarith
    have : s - t = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hx0)
    linarith

lemma arc_zero (u v : Fin 6) : arc u v 0 = pt u := by simp [arc]
lemma arc_one (u v : Fin 6) : arc u v 1 = pt v := by simp [arc]

lemma arc_avoids {u v : Fin 6} (h : octa.Adj u v) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ pt w := by
  intro t ht w he
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp [pt, octa] at h hx hy <;>
    (try norm_num at h) <;>
    nlinarith


lemma arc_cross_0 {v x y : Fin 6} (huv : octa.Adj (0 : Fin 6) v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc (0 : Fin 6) v s = arc x y t → ((0 : Fin 6) = x ∧ v = y) ∨ ((0 : Fin 6) = y ∧ v = x) := by
  intro s hs t ht he
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals simp [octa] at huv hxy
  all_goals try contradiction
  all_goals simp [pt] at hx hy
  all_goals try nlinarith
  all_goals decide


lemma arc_cross_1 {v x y : Fin 6} (huv : octa.Adj (1 : Fin 6) v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc (1 : Fin 6) v s = arc x y t → ((1 : Fin 6) = x ∧ v = y) ∨ ((1 : Fin 6) = y ∧ v = x) := by
  intro s hs t ht he
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals simp [octa] at huv hxy
  all_goals try contradiction
  all_goals simp [pt] at hx hy
  all_goals try nlinarith
  all_goals decide


lemma arc_cross_2 {v x y : Fin 6} (huv : octa.Adj (2 : Fin 6) v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc (2 : Fin 6) v s = arc x y t → ((2 : Fin 6) = x ∧ v = y) ∨ ((2 : Fin 6) = y ∧ v = x) := by
  intro s hs t ht he
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals simp [octa] at huv hxy
  all_goals try contradiction
  all_goals simp [pt] at hx hy
  all_goals try nlinarith
  all_goals decide


lemma arc_cross_3 {v x y : Fin 6} (huv : octa.Adj (3 : Fin 6) v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc (3 : Fin 6) v s = arc x y t → ((3 : Fin 6) = x ∧ v = y) ∨ ((3 : Fin 6) = y ∧ v = x) := by
  intro s hs t ht he
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals simp [octa] at huv hxy
  all_goals try contradiction
  all_goals simp [pt] at hx hy
  all_goals try nlinarith
  all_goals decide


lemma arc_cross_4 {v x y : Fin 6} (huv : octa.Adj (4 : Fin 6) v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc (4 : Fin 6) v s = arc x y t → ((4 : Fin 6) = x ∧ v = y) ∨ ((4 : Fin 6) = y ∧ v = x) := by
  intro s hs t ht he
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals simp [octa] at huv hxy
  all_goals try contradiction
  all_goals simp [pt] at hx hy
  all_goals try nlinarith
  all_goals decide


lemma arc_cross_5 {v x y : Fin 6} (huv : octa.Adj (5 : Fin 6) v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc (5 : Fin 6) v s = arc x y t → ((5 : Fin 6) = x ∧ v = y) ∨ ((5 : Fin 6) = y ∧ v = x) := by
  intro s hs t ht he
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [arc] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals simp [octa] at huv hxy
  all_goals try contradiction
  all_goals simp [pt] at hx hy
  all_goals try nlinarith
  all_goals decide

lemma arc_cross {u v x y : Fin 6} (huv : octa.Adj u v) (hxy : octa.Adj x y) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      arc u v s = arc x y t → (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  fin_cases u
  · exact arc_cross_0 huv hxy
  · exact arc_cross_1 huv hxy
  · exact arc_cross_2 huv hxy
  · exact arc_cross_3 huv hxy
  · exact arc_cross_4 huv hxy
  · exact arc_cross_5 huv hxy

theorem octa_plane : plane46940 octa := by
  refine ⟨pt, arc, pt_inj, ?_, ?_⟩
  · intro u v h
    exact ⟨arc_cont u v, arc_inj h, arc_zero u v, arc_one u v, arc_avoids h⟩
  · intro u v x y huv hxy s hs t ht he
    exact arc_cross huv hxy s hs t ht he
