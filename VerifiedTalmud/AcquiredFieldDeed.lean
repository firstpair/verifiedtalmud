import VerifiedTalmud.Catalog
/-! 150b:12. SOURCE Rabbah bar Isaac on two formulations. MODELING ordered pair of permissions to withdraw the deed and the field after acquisition. -/
namespace Talmud.AcquiredFieldDeed
open Catalog

def unconditional : List String := ["זכו", "בשדה", "זה", "לפלוני", "וכתבו", "לו", "את", "השטר"]
def conditional : List String := ["על", "מנת", "שתכתבו", "לו", "את", "השטר"]

def retract (p : Person) (condition paper land : Prop) :=
  p = «rabba-b-toviya-b-yitzhak» ∧ paper ∧ (land ↔ condition)

theorem asymmetry (c d f : Prop) (h : retract «rabba-b-toviya-b-yitzhak» c d f) :
    (d ∧ ¬ f ↔ ¬ c) ∧ (f → d) := by
  unfold retract at h
  grind

theorem determine (a b d f : Prop) (h : retract «rabba-b-toviya-b-yitzhak» a d f) (k : retract «rabba-b-toviya-b-yitzhak» b d f) :
    a ↔ b := h.2.2.symm.trans k.2.2

theorem independentWriting (d : Prop) :
    (∀ c : Prop, ∃ f : Prop, retract «rabba-b-toviya-b-yitzhak» c d f) ↔ d := by
  exact ⟨fun h => (h True).elim fun _ e => e.2.1, fun e c => ⟨c,rfl,e,Iff.rfl⟩⟩

theorem sharedEnd : unconditional.drop 5 = conditional.drop 3 := by decide

end Talmud.AcquiredFieldDeed
