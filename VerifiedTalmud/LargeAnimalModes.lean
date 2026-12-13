import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 25b:4. The students explain Rav’s revised pulling rule for large animals by the baraita contrasting pulling and Rabbi Shimon’s lifting.
MODEL: Track only the specific modes cited as grounds in this comparison, without excluding other possible modes of transfer.
-/
namespace Talmud.LargeAnimalModes
open Catalog

def test (v : Person) (p l : Prop) := v=«rav» ∧ p ∨ v=«shimon-bar-yochai» ∧ l

theorem criterion (p l : Prop) :
    test «rav» p l ∧ ¬test «shimon-bar-yochai» p l ↔ p ∧ ¬l := by
  simp [test,«rav»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (p l : Prop) (q : test «rav» p l ∨ test «shimon-bar-yochai» p l) :
    ¬(test «rav» p l ∧ test «shimon-bar-yochai» p l) ↔ (p ↔ ¬l) := by
  simp [test,«rav»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LargeAnimalModes
