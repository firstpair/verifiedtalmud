import VerifiedTalmud.Catalog

namespace Talmud.DitchFill
open Catalog
set_option autoImplicit false

/- A qualifying ditch is full throughout. Explicit plans override
   default material treatment. Mixed straw follows the cited qualification. -/
def joined (p : Person) (earth mixed : Bool) (remove : Option Bool) : Bool :=
  match remove with
  | some b => !b
  | none => earth || (p = «rav-chisda» && mixed)

theorem matter (m : Bool) (plan : Option Bool) :
    joined «rav-chisda» true m plan ≠ joined «rav-chisda» false m plan ↔
      plan = none ∧ m = false := by
  cases plan <;> cases m <;> simp [joined]

theorem contrary (e : Bool) :
    joined «rav-chisda» e false (some e) ≠ joined «rav-chisda» e false none := by
  cases e <;> decide

end Talmud.DitchFill
