import VerifiedTalmud.Catalog

namespace Talmud.RetentionDoubt
open Catalog
set_option autoImplicit false

def challenge (p : Person) (f t r : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (¬f ∧ ¬t → r)

theorem inference (f t r : Prop) (x : challenge «rav-huna-b-r-yehoshua» f t r) (y : ¬r) (k : ¬f) : t := by
  unfold challenge at *
  grind

theorem objection : challenge «rav-huna-b-r-yehoshua» True False False ∧ challenge «rav-huna-b-r-yehoshua» True True False := by
  unfold challenge at *
  grind

end Talmud.RetentionDoubt
