import VerifiedTalmud.Catalog

namespace Talmud.LeviteParity
open Catalog
set_option autoImplicit false

def gift (p : Person) (o l : Prop) := p=«rabbi-yannai» ∧ (o ∧ ¬l)

theorem independence (o l c : Prop) (a : o ↔ l) (b : c) : ¬ gift «rabbi-yannai» o l ∧ ¬(c → gift «rabbi-yannai» o l) := by
  unfold gift at *
  grind

theorem contrast (o l : Prop) : (¬ gift «rabbi-yannai» o l ∧ o) ↔ o ∧ l := by
  unfold gift at *
  grind

end Talmud.LeviteParity
