import VerifiedTalmud.Catalog

namespace Talmud.NightSigning
open Catalog
set_option autoImplicit false

def defect (p : Person) (g : Prop) (w s : Nat) := p=«shimon-bar-yochai» ∧ ¬g ∧ w<s

theorem exception (w s : Nat) : defect «shimon-bar-yochai» False w s ∧ ¬defect «shimon-bar-yochai» True w s ↔ w<s := by
  unfold defect at *
  grind

theorem shift (g : Prop) (w s k : Nat) : defect «shimon-bar-yochai» g (w+k) (s+k) ↔ defect «shimon-bar-yochai» g w s := by
  unfold defect at *
  grind

end Talmud.NightSigning
