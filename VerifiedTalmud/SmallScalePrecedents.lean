import VerifiedTalmud.Catalog

namespace Talmud.SmallScalePrecedents
open Catalog

/- SOURCE: Shabbat 102b:2–3.
MODELING: Read Abaye's objection to storing needles and the subsequent objection to frugal equipment as independent screens on proposed examples. Repair denotes the separate board precedent. -/

def needle (p : Person) (rust : Prop) := p=abaye ∧ ¬rust

def stove (scarcity : Prop) := scarcity

def remaining (rust : Prop) (scarcity : Prop) (repair : Prop) := ¬rust ∨ scarcity ∨ repair

theorem survivalOfRepair (rust : Prop) (scarcity : Prop) (repair : Prop) : ¬needle abaye rust → ¬stove scarcity → (remaining rust scarcity repair ↔ repair) := by
  unfold needle stove remaining at *
  grind

theorem exhaustionTest (rust : Prop) (scarcity : Prop) : remaining rust scarcity False ↔ needle abaye rust ∨ stove scarcity := by
  unfold needle stove remaining at *
  grind

end Talmud.SmallScalePrecedents
