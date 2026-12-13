import VerifiedTalmud.Catalog

namespace Talmud.CattleObjection
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 4:4:7.
MODELING: Compare the proposed sex extension in Lakish’s explanation of Joshua with the further extension challenged by Isaac. Hold cattle status fixed. -/

def baseline (female : Prop) (blemished : Prop) := ¬female ∧ ¬blemished

def selective (p : Person) (blemished : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬blemished

theorem sexExtension (female : Prop) (blemished : Prop) : selective «rabbi-shimon-b-lakish» blemished ∧ ¬baseline female blemished ↔ female ∧ ¬blemished := by
  unfold baseline selective at *
  grind

theorem distinctRelaxation (female : Prop) (blemished : Prop) : blemished → ¬selective «rabbi-shimon-b-lakish» blemished ∧ ¬baseline female blemished := by
  unfold selective baseline at *
  grind

end Talmud.CattleObjection
