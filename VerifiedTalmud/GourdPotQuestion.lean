import VerifiedTalmud.Catalog

namespace Talmud.GourdPotQuestion
open Catalog
set_option autoImplicit false

def transfer (p : Person) (t u g : Prop) := p=«rabbi-yirmeyah» ∧ (t ∧ (t ∧ u → g))

theorem premise (t u g : Prop) (x : transfer «rabbi-yirmeyah» t u g) (y : ¬g) : ¬u ∧ t := by
  unfold transfer at *
  grind

theorem openCase : transfer «rabbi-yirmeyah» True False False ∧ transfer «rabbi-yirmeyah» True False True := by
  unfold transfer at *
  grind

end Talmud.GourdPotQuestion
