import VerifiedTalmud.Catalog

namespace Talmud.AnathothProvenance
open Catalog

/- SOURCE: Sanhedrin 95a:1.
MODELING: Jeremiah’s superscription and its use in the Anathoth reading. The geographical identification and the claim about later prophecy are distinct. -/

def citation (p : Person) (origin : Prop) (priest : Prop) := p=«jeremiah» ∧ origin ∧ priest

def bridge (origin : Prop) (priest : Prop) (prophecy : Prop) := origin ∧ priest → prophecy

theorem additionalPremise (origin : Prop) (priest : Prop) (prophecy : Prop) : citation «jeremiah» origin priest → (bridge origin priest prophecy ↔ prophecy) := by
  unfold citation bridge at *
  grind

theorem citationLimit (origin : Prop) (priest : Prop) (prophecy : Prop) : citation «jeremiah» origin priest → ¬prophecy → origin ∧ ¬bridge origin priest prophecy := by
  unfold citation bridge at *
  grind

end Talmud.AnathothProvenance
