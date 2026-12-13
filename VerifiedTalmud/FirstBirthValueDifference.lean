import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 18b:15. One of two ewes has given birth before, with Rabbi Tarfon giving the priest the better male and Rabbi Akiva the leaner on the translation’s reading.
MODEL: Order the two by assessed value and allocate the complementary animal to the owner. This uses the English interpretation of the compressed assessment wording.
-/
namespace Talmud.FirstBirthValueDifference
open Catalog

def test (v : Person) (l h p q : Nat) := l≤h ∧ (v=«rabbi-tarfon» ∧ p=h ∧ q=l ∨ v=«rabbi-akiva» ∧ p=l ∧ q=h)

theorem criterion (l h p q : Nat) (t : test «rabbi-tarfon» l h p q) :
    test «rabbi-akiva» l h q p ∧ p+q=l+h := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (l h p q : Nat) (t : test «rabbi-tarfon» l h p q) :
    test «rabbi-akiva» l h p q ↔ p-q=0 := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.FirstBirthValueDifference
