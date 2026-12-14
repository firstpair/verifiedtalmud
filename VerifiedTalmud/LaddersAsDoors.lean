import VerifiedTalmud.Catalog

namespace Talmud.LaddersAsDoors
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:2:3.
MODELING: Test Yose’s closing phrase conditionally, without deciding whether it is interrogative. Assume effective doorways would permit joint arrangement. Restrict to the wall in Shmuel's statement. -/

def wall (p : Person) (joint : Prop) := p=«shmuel-(amora)» ∧ ¬joint

def reading (p : Person) (offset : Prop) (doors : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (offset → doors)

def bridge (doors : Prop) (joint : Prop) := doors → joint

theorem collision (offset : Prop) (doors : Prop) (joint : Prop) : wall «shmuel-(amora)» joint → reading «rebbi-yose-b-rebbu-abun» offset doors → bridge doors joint → ¬offset := by
  unfold wall reading bridge at *
  grind

theorem doorwayEffectNeeded (offset : Prop) : offset → reading «rebbi-yose-b-rebbu-abun» offset True ∧ wall «shmuel-(amora)» False ∧ ¬bridge True False := by
  unfold wall reading bridge at *
  grind

end Talmud.LaddersAsDoors
