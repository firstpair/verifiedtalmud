import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 70a:13. Rav Huna advises Rav Judah to attend despite absence of a duty. He invokes the honor of the exilarch's household.
MODEL: distinguish obligation and a sufficient reason for voluntary attendance. A recommendation is not taken as evidence of jurisdiction.
-/
namespace Talmud.RespectfulSummons
open Catalog

def counsel (giver addressed : Person) (required honor attend : Prop) :=
  giver = «rav-huna» ∧ addressed = «rav-yehudah-b-yechezkel» ∧
    (attend ↔ required ∨ honor)

theorem mismatch (r h a : Prop) (c : counsel «rav-huna» «rav-yehudah-b-yechezkel» r h a) :
    ¬(a ↔ r) ↔ ¬r ∧ h := by
  unfold counsel at c
  grind

theorem canInfer (h : Prop) :
    (∀ r a, counsel «rav-huna» «rav-yehudah-b-yechezkel» r h a → a → r) ↔ ¬h := by
  constructor
  · intro k t
    exact k False True ⟨rfl,rfl,by simp [t]⟩ trivial
  · unfold counsel
    grind

end Talmud.RespectfulSummons
