import VerifiedTalmud.Catalog

namespace Talmud.GrainTiming
open Catalog
set_option autoImplicit false

/- Keep the baraita's second-year plowings separate from what
   the Mishnah's abbreviated description entails. -/
def detailed (p : Person) (passes sow feast : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ passes = 2 ∧ sow + 70 = feast

theorem prior_window (f : Nat) :
    (∃ n s, detailed «rabbi-yose-b-chalafta» n s f) ↔ 70 ≤ f := by
  constructor
  · rintro ⟨n,s,_,_,e⟩
    omega
  · exact fun h => ⟨2,f-70,rfl,rfl,by omega⟩

theorem timing_blind (p s f : Nat) (h : detailed «rabbi-yose-b-chalafta» p s f) :
    ∃ q, q ≠ p ∧ s+70 = f ∧ ¬detailed «rabbi-yose-b-chalafta» q s f := by
  exact ⟨0,by rw [h.2.1]; decide,h.2.2,fun k => by have := k.2.1; omega⟩

theorem transfer (p q s f : Nat) (h : detailed «rabbi-yose-b-chalafta» p s f)
    (same : p = q) : q > 0 ∧ q ≥ 2 := by
  have := h.2.1
  omega

end Talmud.GrainTiming
