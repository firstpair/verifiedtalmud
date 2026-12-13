import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 53a:4-5. The Gemara compares each authority’s own intermediate dough with the other’s definition.
MODEL: Model whether the proposed stage remains open to Rav Ḥisda’s objection. Rabbi Meir treats his own stage as leaven and the crossed readings already decide status.
-/
namespace Talmud.DoughStageMatrix
open Catalog

def test (v : Person) (stage : Person) (resolved : Prop) := (v=«rabbi-meir» ∧ (stage=«rabbi-meir» ∨ stage=«rabbi-yehudah-b-ilai») ∧ resolved) ∨ (v=«rabbi-yehudah-b-ilai» ∧ ((stage=«rabbi-meir» ∧ resolved) ∨ (stage=«rabbi-yehudah-b-ilai» ∧ ¬resolved)))

theorem criterion (s : Person) (r : Prop) :
    (test «rabbi-meir» s r ∧ test «rabbi-yehudah-b-ilai» s r) ↔ s=«rabbi-meir» ∧ r := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (s : Person) (r : Prop) :
    (test «rabbi-yehudah-b-ilai» s r ∧ ¬test «rabbi-meir» s r) ↔ s=«rabbi-yehudah-b-ilai» ∧ ¬r := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DoughStageMatrix
