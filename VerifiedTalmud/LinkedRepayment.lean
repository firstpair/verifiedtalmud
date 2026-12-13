import VerifiedTalmud.Catalog

namespace Talmud.LinkedRepayment
open Catalog
set_option autoImplicit false

/- The two reported rulings constrain an abstract assessment rule. -/
def reports (speaker : Person) (weak : Bool → Prop) :=
  speaker = «rav-pappa» ∧ ¬weak false ∧ weak true

theorem reconstruction (w : Bool → Prop) (h : reports «rav-pappa» w) (linked : Bool) :
    w linked ↔ linked = true := by
  cases linked <;> simp [h.2.1,h.2.2]

theorem insufficient (w : Bool → Prop) (h : reports «rav-pappa» w) :
    ¬∃ byAmount : Nat → Prop, ∀ linked, w linked ↔ byAmount 100 := by
  rintro ⟨f,hf⟩
  exact h.2.1 ((hf false).mpr ((hf true).mp h.2.2))

end Talmud.LinkedRepayment
