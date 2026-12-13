import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionSurplus
open Catalog
set_option autoImplicit false

def profile (p : Person) (o b g : Prop) := p=«shimon-bar-yochai» ∧ (o ∧ ¬b ∧ ¬g)

theorem split (o b g : Prop) (h : profile «shimon-bar-yochai» o b g) : (b ↔ g) ∧ ¬(o ↔ b) ∧ ¬(o ↔ g) := by
  unfold profile at *
  grind

theorem communal_barrier (o b g u c : Prop) (h : profile «shimon-bar-yochai» o b g) (a : u) : ((u ∧ ¬c) ↔ g) ↔ c := by
  unfold profile at *
  grind

end Talmud.SubstitutionSurplus
