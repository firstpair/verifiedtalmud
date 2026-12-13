import VerifiedTalmud.Catalog

namespace Talmud.RepeatedMarriageList
open Catalog

/- SOURCE: Pesachim 113b:10–11.
MODELING: Test the first tanna's suggested counterexamples to adding another blanket category to the original four. Model only these possible explanations, not judgments of particular people. -/

def added (repeated : Prop) := repeated

def unexplained (repeated : Prop) (largeSettlement : Prop) (children : Prop) := repeated ∧ ¬largeSettlement ∧ ¬children

theorem explanatoryException (repeated : Prop) (largeSettlement : Prop) (children : Prop) : added repeated ∧ ¬unexplained repeated largeSettlement children ↔ repeated ∧ (largeSettlement ∨ children) := by
  unfold added unexplained at *
  grind

theorem independentExplanations (repeated : Prop) (largeSettlement : Prop) (children : Prop) : unexplained repeated False children ∧ ¬unexplained repeated largeSettlement children ↔ repeated ∧ largeSettlement ∧ ¬children := by
  unfold unexplained at *
  grind

end Talmud.RepeatedMarriageList
