import VerifiedTalmud.Catalog

namespace Talmud.PartialAgreementOnRending
open Catalog

/- SOURCE: Horayot 12b:15–19.
MODELING: Shmuel accepts Rabbi Yehuda's requirement of splitting the neckline for a recognized tear yet permits the distinct lower action by a High Priest. Keep the action and its classification apart. -/

def criterion (p : Person) (edge : Prop) (validTear : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (validTear → edge)

def lower (p : Person) (edge : Prop) (highAction : Prop) := p=«shmuel-(amora)» ∧ highAction ∧ ¬edge

def abstain (highAction : Prop) := ¬highAction

theorem differentPredicate (edge : Prop) (validTear : Prop) (highAction : Prop) : criterion «rabbi-yehudah-b-ilai» edge validTear → lower «shmuel-(amora)» edge highAction → highAction ∧ ¬validTear := by
  unfold criterion lower at *
  grind

theorem selectiveAgreement (edge : Prop) (validTear : Prop) (highAction : Prop) : lower «shmuel-(amora)» edge highAction → (criterion «rabbi-yehudah-b-ilai» edge validTear ∧ ¬abstain highAction ↔ ¬validTear) := by
  unfold criterion lower abstain at *
  grind

end Talmud.PartialAgreementOnRending
