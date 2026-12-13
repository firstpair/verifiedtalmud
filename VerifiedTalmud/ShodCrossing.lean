import VerifiedTalmud.Catalog

namespace Talmud.ShodCrossing
open Catalog

/- SOURCE: Yoma 78a:3.
MODELING: Use Nehemiah's paired observation about Ammi and Assi as evidence against a categorical denial of crossing in the usual manner of wear. This is a record of conduct, not universal permission. -/

def seen (p : Person) (amiCross : Prop) (amiWorn : Prop) := p=«rabbi-ammi» ∧ amiCross ∧ amiWorn

def other (p : Person) (assiCross : Prop) (assiWorn : Prop) := p=«rabbi-assi» ∧ assiCross ∧ assiWorn

def blanket (amiCross : Prop) (assiCross : Prop) (amiWorn : Prop) (assiWorn : Prop) := (amiWorn → ¬amiCross) ∧ (assiWorn → ¬assiCross)

theorem independentCounterexamples (amiCross : Prop) (assiCross : Prop) (amiWorn : Prop) (assiWorn : Prop) : seen «rabbi-ammi» amiCross amiWorn ∨ other «rabbi-assi» assiCross assiWorn → ¬blanket amiCross assiCross amiWorn assiWorn := by
  unfold seen other blanket at *
  grind

theorem necessityRemainsOpen (amiCross : Prop) (assiCross : Prop) (amiWorn : Prop) (assiWorn : Prop) : seen «rabbi-ammi» amiCross amiWorn → other «rabbi-assi» assiCross assiWorn → (amiCross → amiWorn) ∧ (assiCross → assiWorn) ∧ ¬(amiCross ∧ ¬amiWorn ∨ assiCross ∧ ¬assiWorn) := by
  unfold seen other at *
  grind

end Talmud.ShodCrossing
