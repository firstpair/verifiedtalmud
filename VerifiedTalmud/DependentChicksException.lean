import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 42b:10. Rav Ashi treats chicks still dependent on their mother like eggs in both tree cases.
MODEL: Compare the unqualified chick distinction to the dependence restriction. Test only the permission concerning the offspring.
-/
namespace Talmud.DependentChicksException
open Catalog

def test (v : Person) (c d s : Prop) := v=«rav-ashi» ∧ (c ∧ (s → ¬d))

theorem criterion (c d : Prop) :
    test «rav-ashi» c d False ∧ ¬test «rav-ashi» c d True ↔ c ∧ d := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) (q : test «rav-ashi» c d True) :
    test «rav-ashi» c (¬d) False ∧ ¬test «rav-ashi» c (¬d) True ∧ ¬test «rav-ashi» (¬c) d False := by
  simp [test] at * <;> grind

end Talmud.DependentChicksException
