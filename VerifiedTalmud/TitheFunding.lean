import VerifiedTalmud.Catalog

namespace Talmud.TitheFunding
open Catalog
set_option autoImplicit false

def funds (p : Person) (t w : Prop) := (p=«rav-nachman-b-yaakov» ∨ p=«rav-chisda») ∧ (t → w)

theorem agree (t w : Prop) : (funds «rav-nachman-b-yaakov» t w ∧ funds «rav-chisda» t w) ↔ ¬t ∨ w := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  unfold funds at *
  grind

theorem switch (t w : Prop) (x : funds «rav-nachman-b-yaakov» t w) : ¬funds «rav-chisda» True w ↔ ¬t ∧ ¬w := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  unfold funds at *
  grind

end Talmud.TitheFunding
