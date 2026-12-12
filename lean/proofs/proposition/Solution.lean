import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨m, hm, hval⟩ := h 14 1 (by decide)
  have hm4 : m = 4 := by norm_num at hval; exact_mod_cast hval
  subst m
  let placement : Finset (Finset (ℕ × ℕ)) :=
    {{(0, 0), (1, 0)}, {(3, 0), (4, 0)}, {(6, 0), (7, 0)},
     {(9, 0), (10, 0)}, {(12, 0), (13, 0)}}
  have h5 := hm.2 (show 5 ∈ _ from ⟨placement, by decide, ?_, ?_⟩)
  · omega
  · intro s hs
    have hs' : s = {(0, 0), (1, 0)} ∨ s = {(3, 0), (4, 0)} ∨
        s = {(6, 0), (7, 0)} ∨ s = {(9, 0), (10, 0)} ∨
        s = {(12, 0), (13, 0)} := by
      simpa only [placement, Finset.mem_insert, Finset.mem_singleton] using hs
    rcases hs' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), (1, 0), rfl, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨(3, 0), (4, 0), rfl, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨(6, 0), (7, 0), rfl, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨(9, 0), (10, 0), rfl, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨(12, 0), (13, 0), rfl, by decide, by decide, by decide, by decide, by decide⟩
  · intro s hs t ht hst p hp q hq
    simp only [placement, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals try exact (hst rfl).elim
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
