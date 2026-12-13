import VerifiedTalmud.Catalog

namespace Talmud.SeparateExclusion
open Catalog
set_option autoImplicit false

def needed (p : Person) (eat other : Prop) := p=«rav-pappa» ∧ (¬eat → other)

theorem eliminate (e o : Prop) (a : needed «rav-pappa» e o) (b : ¬o) : e := by
  unfold needed at *
  grind

theorem limit (e o : Prop) (b : o) : needed «rav-pappa» e o ∧ needed «rav-pappa» (¬e) o := by
  unfold needed at *
  grind

end Talmud.SeparateExclusion
