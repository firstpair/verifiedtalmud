import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 69a:6-9. Rav Yeimar’s found-property objection forces Rav Ashi’s distinction between general gain and benefit from these assets.
MODEL: For the second daughter compare only the suggested grounds of forfeiture. Benefits from inheritance and outside property are entered as nonnegative amounts and any positive gain represents abundance in its category.
-/
namespace Talmud.EstateAbundanceSource
open Catalog

def test (v : Person) (e o : Nat) := (v=«rav-yeimar» ∧ 0<e+o) ∨ (v=«rav-ashi» ∧ 0<e)

theorem criterion (e o : Nat) :
    test «rav-yeimar» e o ∧ ¬test «rav-ashi» e o ↔ e=0 ∧ 0<o := by
  simp [test,«rav-yeimar»,«rav-ashi»] at * <;> grind

theorem boundary (e o : Nat) (h : 0<e+o) :
    (test «rav-ashi» e o ↔ ¬test «rav-ashi» o e) ↔ e=0 ∨ o=0 := by
  simp [test,«rav-yeimar»,«rav-ashi»] at * <;> grind

end Talmud.EstateAbundanceSource
