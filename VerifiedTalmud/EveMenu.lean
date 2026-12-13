import VerifiedTalmud.Catalog

namespace Talmud.EveMenu
open Catalog

/- SOURCE: Taanit 26b:3.
MODELING: Compare the explicit menu restrictions with one possible reading of Rabban Simeon's change as reducing the usual number of dishes. This numerical reading is conditional, not the only possible meaning of change. -/

def menu (dishes : Nat) (meat : Prop) (wine : Prop) := dishes<2 ∧ ¬meat ∧ ¬wine

def reduction (p : Person) (dishes : Nat) (usual : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ dishes<usual

theorem changeWithoutCompliance (usual : Nat) (meat : Prop) (wine : Prop) : ¬meat → ¬wine → (reduction «rabban-shimon-b-gamliel-(ii)» 2 usual ∧ ¬menu 2 meat wine ↔ usual>2) := by
  unfold menu reduction at *
  grind

theorem largeNormalMeal (dishes : Nat) (usual : Nat) (meat : Prop) (wine : Prop) : 2≤usual → menu dishes meat wine → reduction «rabban-shimon-b-gamliel-(ii)» dishes usual := by
  unfold menu reduction at *
  grind

end Talmud.EveMenu
