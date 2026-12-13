import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 16a:4. Yehuda denies the expected recovery of a damaged animal and the Sages propose offspring as another reason for retention.
MODEL: Compare the two proposed retention grounds as possibilities, without deciding the factual dispute about reproduction.
-/
namespace Talmud.DamagedAnimalRetention
open Catalog

def test (v : Person) (includeBirth recovery birth : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (recovery ∨ includeBirth ∧ birth)

theorem criterion (r b : Prop) :
    test «rabbi-yehudah-b-ilai» True r b ∧ ¬test «rabbi-yehudah-b-ilai» False r b ↔ b ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (r b : Prop) :
    ¬test «rabbi-yehudah-b-ilai» False r b ∧ ¬test «rabbi-yehudah-b-ilai» True r b ↔ ¬r ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.DamagedAnimalRetention
