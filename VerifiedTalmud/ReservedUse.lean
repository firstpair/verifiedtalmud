import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 50a:7-10. Meir gives priority to present service and Judah to title during the seller’s reserved thirty days.
MODEL: Test only the stated criteria in the two views, treating title and service as separate predicates. Other positions are not modeled.
-/
namespace Talmud.ReservedUse
open Catalog

def included (v : Person) (service title : Prop) :=
  if v=«rabbi-meir» then service else title

theorem separation (s t : Prop) :
    ¬(included «rabbi-meir» s t ↔ included «rabbi-yehudah-b-ilai» s t) ↔ (s ∨ t) ∧ ¬(s ∧ t) := by
  simp [included,«rabbi-meir»,«rabbi-yehudah-b-ilai»] <;> grind

theorem dual (s t : Prop) :
    (included «rabbi-meir» s t ↔ included «rabbi-yehudah-b-ilai» (¬s) (¬t)) ↔ ¬(s↔t) := by
  simp [included,«rabbi-meir»,«rabbi-yehudah-b-ilai»] <;> grind

end Talmud.ReservedUse
