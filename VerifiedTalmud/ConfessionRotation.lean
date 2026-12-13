import VerifiedTalmud.Catalog

namespace Talmud.ConfessionRotation
open Catalog
set_option autoImplicit false

/- Encode positions of unintentional, deliberate and rebellious acts. -/
def orderAt (p : Person) (u d r : Nat) :=
  if p = «rabbi-meir» then d < r ∧ r < u else u < d ∧ d < r

theorem rotate (u d r : Nat) (h : orderAt «rabbi-meir» u d r) :
    ¬orderAt «rav» u d r ∧ ∀ x, orderAt «rav» x d r ↔ x < d := by
  simp [orderAt] at h
  simp only [orderAt,show «rav» ≠ «rabbi-meir» by decide,ite_false]
  exact ⟨by omega,fun x => by omega⟩

theorem relocate (u d r : Nat) (h : orderAt «rav» u d r) :
    (∃ v, orderAt «rabbi-meir» v d r) ∧ ¬∃ s, orderAt «rabbi-meir» u d s := by
  simp [orderAt,show «rav» ≠ «rabbi-meir» by decide] at h
  refine ⟨⟨r+1,by simp [orderAt,h.2]⟩,?_⟩
  rintro ⟨s,hs⟩
  simp [orderAt] at hs
  omega

end Talmud.ConfessionRotation
