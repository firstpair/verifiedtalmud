import VerifiedTalmud.Catalog

namespace Talmud.UnsignedDelivery
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:4:1.
MODELING: Model sufficiency of witnessed delivery for Eleazar’s unsigned case. The input for signed instruments is left arbitrary. A false answer when delivery is not established means no conclusion by this particular route. -/

def sufficient (p : Person) (delivered signed signedRule : Prop) :=
  p=«rabbi-elazar-b-shamua» ∧ ((¬signed ∧ delivered) ∨ (signed ∧ signedRule))

theorem robust (d s : Prop) :
    (∀ rule, sufficient «rabbi-elazar-b-shamua» d s rule) ↔ d ∧ ¬s := by
  constructor
  · intro h
    have a := h False
    unfold sufficient at a
    grind
  · unfold sufficient
    grind

theorem signatureOnly (rule : Prop) :
    ¬∃ f : Prop → Prop, ∀ d s, f s ↔ sufficient «rabbi-elazar-b-shamua» d s rule := by
  rintro ⟨f,h⟩
  have a := h True False
  have b := h False False
  simp [sufficient] at a b
  contradiction

theorem undecided (s d : Prop) :
    (sufficient «rabbi-elazar-b-shamua» d s True ↔ sufficient «rabbi-elazar-b-shamua» d s False)
      ↔ ¬s := by
  unfold sufficient
  grind

end Talmud.UnsignedDelivery
