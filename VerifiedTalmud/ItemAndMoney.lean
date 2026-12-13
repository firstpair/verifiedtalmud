import VerifiedTalmud.Catalog

namespace Talmud.ItemAndMoney
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:8:3.
MODELING: Isolate the challenge reported in Jeremiah’s name. The human firstborn is offered against an unrestricted implication from a redemption duty to a bar on benefit. -/

def objection (p : Person) (redemption : Prop) (benefit : Prop) := p=«rabbi-yirmeyah» ∧ (redemption → ¬benefit)

def limited (redemption : Prop) (benefit : Prop) (human : Prop) := redemption ∧ ¬human → ¬benefit

theorem counterexample (redemption : Prop) (benefit : Prop) : ¬objection «rabbi-yirmeyah» redemption benefit ↔ redemption ∧ benefit := by
  unfold objection at *
  grind

theorem restrictedInference (redemption : Prop) (benefit : Prop) (human : Prop) : redemption → benefit → (limited redemption benefit human ∧ ¬objection «rabbi-yirmeyah» redemption benefit ↔ human) := by
  unfold objection limited at *
  grind

end Talmud.ItemAndMoney
