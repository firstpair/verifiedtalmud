import VerifiedTalmud.Catalog

namespace Talmud.WitnessAddress
open Catalog
set_option autoImplicit false

/- A routing policy can consult both the council seat and the head's location. -/
def ordinance (reporter authority : Person) (route : Nat → Nat → Nat) :=
  reporter = «rabbi-yehoshua-b-korha» ∧ authority = «rabban-yochanan-b-zakkai» ∧
  ∀ seat head, route seat head = seat

theorem invariant (r : Nat → Nat → Nat)
    (h : ordinance «rabbi-yehoshua-b-korha» «rabban-yochanan-b-zakkai» r)
    (a b x y : Nat) : r a x = r b y ↔ a = b := by rw [h.2.2,h.2.2]

theorem cannot_follow_head (r : Nat → Nat → Nat)
    (h : ordinance «rabbi-yehoshua-b-korha» «rabban-yochanan-b-zakkai» r) :
    ¬∃ f : Nat → Nat, ∀ seat head, r seat head = f head := by
  rintro ⟨f,hf⟩
  have e := (invariant r h 0 1 0 0).mp ((hf 0 0).trans (hf 1 0).symm)
  omega

theorem agreement_when_present (r : Nat → Nat → Nat)
    (h : ordinance «rabbi-yehoshua-b-korha» «rabban-yochanan-b-zakkai» r)
    (x y : Nat) : r x y = y ↔ x = y := by rw [h.2.2]

end Talmud.WitnessAddress
