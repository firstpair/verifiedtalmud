import VerifiedTalmud.Catalog

namespace Talmud.MajorityProduce
open Catalog

/- SOURCE: Jerusalem Talmud Demai 5:8:10.
MODELING: Distinguish the two produce categories as possible grounds for the same bar on tithing across lots in Johanan’s explanation. -/

def pair (p : Person) (uncertain : Prop) (certain : Prop) (transfer : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (uncertain → ¬transfer) ∧ (certain → ¬transfer)

def limited (uncertain : Prop) (transfer : Prop) := uncertain → ¬transfer

theorem extension (uncertain : Prop) (certain : Prop) (transfer : Prop) : limited uncertain transfer ∧ ¬pair «rabbi-yochanan-b-napacha» uncertain certain transfer ↔ certain ∧ transfer ∧ ¬uncertain := by
  unfold pair limited at *
  grind

theorem sharedOutcome (uncertain : Prop) (certain : Prop) (transfer : Prop) : uncertain ∨ certain → (pair «rabbi-yochanan-b-napacha» uncertain certain transfer ↔ ¬transfer) := by
  unfold pair at *
  grind

end Talmud.MajorityProduce
