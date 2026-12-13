import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 28a:6-9. Rabba stresses destination while Rav Yosef stresses dissolution. The closing answers qualify the examples.
MODEL: Compare their respective reasons for requiring prior reduction in the sea cases. Treat remoteness and dissolution as independent in testing the explanations.
-/
namespace Talmud.TwoSeaRationales
open Catalog

def test (v : Person) (remote dissolves : Prop) := (v=«rabbah-b-nachmani» ∧ ¬remote) ∨ (v=«rav-yosef-b-chiyya» ∧ ¬dissolves)

theorem criterion (r d : Prop) :
    (test «rabbah-b-nachmani» r d ↔ test «rav-yosef-b-chiyya» r d) ↔ (r ↔ d) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (r d : Prop) :
    (test «rabbah-b-nachmani» r d ∧ ¬test «rav-yosef-b-chiyya» r d) ↔ (test «rav-yosef-b-chiyya» (¬r) (¬d) ∧ ¬test «rabbah-b-nachmani» (¬r) (¬d)) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.TwoSeaRationales
