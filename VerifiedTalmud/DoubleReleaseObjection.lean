import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 45a:22-23. The analogy to maamar distinguishes ending the added bond by document and the underlying tie by halitzah.
MODEL: Test only the objection before Rav’s reply, with two outstanding ties and two independent releases.
-/
namespace Talmud.DoubleReleaseObjection
open Catalog

def test (m z g h : Prop) := (m → g) ∧ (z → h)

theorem criterion (m z g h : Prop) :
    test m z g h ∧ ¬test m z g False ↔ (m → g) ∧ z ∧ h := by
  simp [test] at * <;> grind

theorem boundary (m z : Prop) :
    test m z True False ∨ test m z False True ↔ ¬(m ∧ z) := by
  simp [test] at * <;> grind

end Talmud.DoubleReleaseObjection
