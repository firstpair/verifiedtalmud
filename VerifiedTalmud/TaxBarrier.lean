import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 21b:10-11. Rav Huna son of Rav Yehoshua distinguishes a taxed outsider from another town’s untaxed entrant.
MODEL: Compare outsiders and same-alley entrants only, omitting the expressly unresolved different-alley case and special professions.
-/
namespace Talmud.TaxBarrier
open Catalog

def test (v : Person) (outsider pays : Prop) := v=«rav-huna-b-r-yehoshua» ∧ outsider ∧ ¬pays

theorem switch (o : Prop) :
    (test «rav-huna-b-r-yehoshua» o False ∧ ¬test «rav-huna-b-r-yehoshua» o True) ↔ o := by
  simp [test] at * <;> grind

theorem ambiguous (o p : Prop) :
    (¬test «rav-huna-b-r-yehoshua» o p ∧ ¬p) ↔ ¬o ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.TaxBarrier
