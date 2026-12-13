import VerifiedTalmud.Catalog

namespace Talmud.WheatGarments
open Catalog

/- SOURCE: Sanhedrin 90b:20.
MODELING: Represent the analogy by an ordered pair of cases. Cleopatra’s question presupposes rising. Meir’s answer focuses on the righteous. This is a conditional reconstruction of the analogy, with no historical or empirical premise. -/

inductive Case where | grain | righteous
def premises (questioner teacher : Person) (covered : Case → Prop) :=
  questioner = «cleopatra» ∧ teacher = «rabbi-meir» ∧ covered .grain
def bridge (covered : Case → Prop) :=
  covered .grain → covered .righteous

theorem depends {c} (h : premises «cleopatra» «rabbi-meir» c) :
    c .righteous ↔ bridge c := by
  exact ⟨fun e _ => e,fun step => step h.2.2⟩

theorem analogyNeeded : ∃ c, premises «cleopatra» «rabbi-meir» c ∧ ¬ c .righteous := by
  exact ⟨fun x => x = .grain,⟨rfl,rfl,rfl⟩,fun h => by cases h⟩

theorem noNumericalConclusion :
    ∃ layers : Case → Nat,
      premises «cleopatra» «rabbi-meir» (fun x => 0 < layers x) ∧
      bridge (fun x => 0 < layers x) ∧ layers .righteous < layers .grain := by
  exact ⟨(fun | .grain => 2 | .righteous => 1),⟨rfl,rfl,by decide⟩,fun _ => by decide,by decide⟩

end Talmud.WheatGarments
