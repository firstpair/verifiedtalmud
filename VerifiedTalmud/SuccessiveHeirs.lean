import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveHeirs
open Catalog
set_option autoImplicit false

def admissible (p : Person) (heir maintenance passes : Prop) :=
  p = «rava» ∧ maintenance ∧ (heir → ¬passes)

theorem infer (h m s : Prop) (a : admissible «rava» h m s) (later : s) :
    ¬h ∧ m := by
  unfold admissible at *
  grind

theorem noConverse :
    admissible «rava» True True False ∧ admissible «rava» False True False := by
  unfold admissible at *
  grind

end Talmud.SuccessiveHeirs
