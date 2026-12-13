import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 23a:5-7. Ameimar distinguishes a vow made in public from one made subject to public consent.
MODEL: Separate a public ceremony p from the additional consent condition c. Model only the two explicit cases, with r indicating that nullification is available and at least one public feature required. Give the consent condition precedence.
-/
namespace Talmud.PublicVowDistinction
open Catalog

def test (v : Person) (p c r : Prop) := v=«amemar» ∧ ((p ∨ c) ∧ (r ↔ ¬c))

theorem criterion (p c : Prop) :
    test «amemar» p c True ↔ p ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (p r : Prop) :
    test «amemar» p True r ∧ test «amemar» (¬p) True r ↔ ¬r := by
  simp [test] at * <;> grind

end Talmud.PublicVowDistinction
