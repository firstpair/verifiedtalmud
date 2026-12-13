import VerifiedTalmud.Catalog

namespace Talmud.LoadedVineAdmissionInterpretation
open Catalog

/- SOURCE: Sanhedrin 15a:11–12.
MODELING: Compare the oath trigger for attached grapes. Use Rabbi Yose ben Hanina's harvest-ready case with the proposed loss qualification. Hold other oath prerequisites fixed. -/

def movable (p : Person) (claimed : Nat) (admitted : Nat) (ripe : Prop) (loss : Prop) := p=«rabbi-meir» ∧ ripe ∧ loss ∧ 0<admitted ∧ admitted<claimed

theorem evidenceOfDivision (claimed : Nat) (admitted : Nat) (ripe : Prop) (loss : Prop) : movable «rabbi-meir» claimed admitted ripe loss → 0<claimed-admitted ∧ 2≤claimed := by
  unfold movable at *
  grind

theorem whyTheAnalogyFails (ripe : Prop) (loss : Prop) : ripe → (movable «rabbi-meir» 10 5 ripe loss ↔ loss) := by
  unfold movable at *
  grind

end Talmud.LoadedVineAdmissionInterpretation
