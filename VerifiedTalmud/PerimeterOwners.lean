import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 109b:8-10. Rava distinguishes four current owners from one who acquired all four plots. Admon and the Rabbis disagree in the latter case.
MODEL: Limit to the three described configurations. Test whether the particular restoration defense defeats the path claim.
-/
namespace Talmud.PerimeterOwners
open Catalog

def test (v : Person) (single fourEarlier : Prop) := ¬single ∨ (v=«rava» ∧ fourEarlier)

theorem isolate (s f : Prop) :
    test «rava» s f ∧ ¬test «admon» s f ↔ s ∧ f := by
  simp [test,«rava»,«admon»] at * <;> grind

theorem irrelevance (s : Prop) :
    (test «rava» s True ↔ test «rava» s False) ↔ ¬s := by
  simp [test] at * <;> grind

end Talmud.PerimeterOwners
