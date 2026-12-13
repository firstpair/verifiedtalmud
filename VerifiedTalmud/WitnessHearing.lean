import VerifiedTalmud.Catalog

namespace Talmud.WitnessHearing
open Catalog
set_option autoImplicit false

/- The two channels considered are ordinary witnessing and a report
   about a conversion before a specified court. -/
def accepts (p : Person) (direct court : Prop) :=
  p = «rav-sheshet» ∧ (direct ∨ court)

theorem extra (d c : Prop) :
    (accepts «rav-sheshet» d c ∧ ¬d) ↔ c ∧ ¬d := by
  unfold accepts
  grind

theorem indistinguishable (c : Prop) :
    (accepts «rav-sheshet» True c ↔ accepts «rav-sheshet» False c) ↔ c := by
  simp [accepts]

theorem no_direct_filter :
    ¬∃ rule : Prop → Prop, ∀ d c, accepts «rav-sheshet» d c ↔ rule d := by
  rintro ⟨f,h⟩
  have a := h False False
  have b := h False True
  simp [accepts] at a b
  contradiction

end Talmud.WitnessHearing
