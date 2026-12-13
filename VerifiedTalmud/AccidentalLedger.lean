import VerifiedTalmud.Catalog

namespace Talmud.AccidentalLedger
open Catalog

/- SOURCE: Yevamot 54a:9.
MODELING: Rabbah’s unintentional case counts four monetary heads and omits humiliation. Hold the individual assessments fixed in common units, comparing the hypothetical addition of that head. -/

def accidentalLedger (p : Person) (damage : Nat) (pain : Nat) (lost : Nat) (care : Nat) (total : Nat) := p=«rabbah-b-nachmani» ∧ (total=damage+pain+lost+care)

theorem criterion (damage : Nat) (pain : Nat) (lost : Nat) (care : Nat) (total : Nat) (h : accidentalLedger «rabbah-b-nachmani» damage pain lost care total) : total-(damage+lost)=pain+care := by
  unfold accidentalLedger at *
  grind

theorem consequence (damage : Nat) (pain : Nat) (lost : Nat) (care : Nat) (total : Nat) (extra : Nat) (h : accidentalLedger «rabbah-b-nachmani» damage pain lost care total) : accidentalLedger «rabbah-b-nachmani» damage pain lost care (total+extra) ↔ extra=0 := by
  unfold accidentalLedger at *
  grind

end Talmud.AccidentalLedger
