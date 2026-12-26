import Gen.Asympt
import Gen.Chosen
import Gen.Construction
import Gen.Dichotomy
import Gen.Minor
import Gen.Proportional

namespace Gen

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem achieve_helper (M : X → Matrix Y Z ℚ) (hs : 0 < mass M)
    (h : Helper M (Fin 2)) : Achieve M := by
  intro a ha
  obtain ⟨n, hn, hlarge⟩ := large_scale (mass M) (Fintype.card Y)
    (3*Fintype.card X+3) hs a ha
  obtain ⟨N, d, K, W, hN, hd, hc, hsize, hsub, hw⟩ := chosen M hs n
  have hout := pure_hit (pure_batch h hn hN hc K W hsub hw)
  have he := out_cards N d n
  have hp := he.symm ▸ (show 0 < (N*d)^(n^2) from by positivity)
  refine ⟨_, _, _, ?_, Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp,
    hout, ?_⟩
  · positivity
  · rw [he]
    exact hlarge (N*d) (Nat.mul_pos hN hd) hsize

/-- The transposed construction changes the roles of the two matrix indices
throughout. No operation combines the two legs. -/
theorem achieve_flip (M : X → Matrix Y Z ℚ) (h : Achieve (flip M)) : Achieve M := by
  intro a ha
  obtain ⟨k, m, s, hk, hm, hs, he, hr⟩ := h a (by rwa [mass_flip])
  unfold hit at he
  exact ⟨k, m, s, hk, hm, hs, pure_flip he, hr⟩

theorem achieve (M : X → Matrix Y Z ℚ) (hs : 0 < mass M) : Achieve M := by
  rcases matrix_cases M with ⟨P, c, hc⟩ | ⟨x, y, v, i, j, he⟩ | ⟨x, y, v, i, j, he⟩
  · exact prop_achieve M hs P c hc
  · exact achieve_helper M hs (minor_helper M x y v i j he)
  · exact achieve_flip M (achieve_helper (flip M) (by rwa [mass_flip])
      (minor_helper (flip M) x y v i j he))

end Gen
