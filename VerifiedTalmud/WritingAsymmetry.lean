import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 5a:6. Rava excludes divorce by money. The analogy to betrothal prevents using writing to exclude betrothal by document.
MODEL: Compare only the two proposed exclusions and assume one must be chosen.
-/
namespace Talmud.WritingAsymmetry
open Catalog

def test (v : Person) (moneyDivorce writtenBetrothal : Prop) := v=«rava» ∧ (moneyDivorce ↔ ¬writtenBetrothal)

theorem select (m w : Prop) (h : test «rava» m w) (k : w) :
    ¬m ∧ ¬test «rava» True w := by
  simp [test] at * <;> grind

theorem reverse (m w : Prop) :
    (test «rava» m w ∧ ¬w) ↔ m ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.WritingAsymmetry
