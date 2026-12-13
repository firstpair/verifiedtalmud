import VerifiedTalmud.Catalog

namespace Talmud.CapTransfer
open Catalog

/- SOURCE: Gittin 39b:13–17.
MODELING: For a proposed non-documentary transfer, model two independent reasons for failure. A correctly supplied object removes only the particular defect identified in the story. -/

def refusal (judge : Person) (documentOnly ownerObject : Prop) :=
  judge = «rav-nachman-b-yaakov» ∧ (documentOnly ∨ ownerObject)

theorem inconclusive (d : Prop) :
    refusal «rav-nachman-b-yaakov» d True ∧ refusal «rav-nachman-b-yaakov» (¬ d) True := by
  simp [refusal]

theorem distinguishingTrial (o : Prop) :
    (refusal «rav-nachman-b-yaakov» True o ∧ ¬ refusal «rav-nachman-b-yaakov» False o) ↔
    ¬ o := by
  simp [refusal]

def transmission (speaker : Person) (strict : Prop) :=
  (speaker = «rami-b-hama» ∧ strict) ∨ (speaker = «rav-yosef-b-chama» ∧ ¬ strict)

theorem compatibleReports :
    ∃ a b : Prop, transmission «rami-b-hama» a ∧ transmission «rav-yosef-b-chama» b ∧
      refusal «rav-nachman-b-yaakov» a True ∧ refusal «rav-nachman-b-yaakov» b True ∧ ¬ (a ↔ b) := by
  exact ⟨True,False,Or.inl ⟨rfl,trivial⟩,Or.inr ⟨rfl,id⟩,⟨rfl,Or.inr trivial⟩,
    ⟨rfl,Or.inr trivial⟩,fun e => e.mp trivial⟩

end Talmud.CapTransfer
