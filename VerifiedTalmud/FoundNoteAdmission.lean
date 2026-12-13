import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 13b:2-5. Elazar and Yoḥanan locate the dispute differently. Meir’s reported return instruction distinguishes unguaranteed notes by the debtor’s admission.
MODEL: In the guarantee case hold both parties’ assent or its absence fixed. Test Meir’s cited baraita as evidence, without extending the inference to collection.
-/
namespace Talmud.FoundNoteAdmission
open Catalog

def returned (v : Person) (guarantee admitDebt : Prop) :=
  v=«rabbi-meir» ∧ ¬guarantee ∧ admitDebt

theorem admission (g : Prop) :
    (∀ a, returned «rabbi-meir» g a ↔ a) ↔ ¬g := by
  constructor
  · intro h; exact ((h True).mpr trivial).2.1
  · intro h a; simp [returned,h]

theorem evidence (a : Prop) :
    ¬(returned «rabbi-meir» True a ↔ returned «rabbi-meir» False a) ↔ a := by
  simp [returned]

end Talmud.FoundNoteAdmission
