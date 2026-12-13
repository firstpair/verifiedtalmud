import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:2:3. Rav Huna reports three successive replies by Rav, with certainty only in the middle.
MODEL: The flags record presence at each reply. Model the last reply heard by a nonempty selection, not the legal conclusion for a goring ox.
-/
namespace Talmud.MissingMiddleWitness
open Catalog

def test (v w : Person) (a b c r : Prop) := v=«rav-huna» ∧ w=«rav» ∧ ((a ∨ b ∨ c) ∧ (r ↔ b ∧ ¬c))

theorem criterion (a b c : Prop) :
    test «rav-huna» «rav» a b c True ∧ test «rav-huna» «rav» a b True False ↔ b ∧ ¬c := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rav-huna» «rav» a b c False) (k : b) :
    c ∧ ¬test «rav-huna» «rav» a True False False := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.MissingMiddleWitness
