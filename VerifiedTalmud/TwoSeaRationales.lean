import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 28a:6-9. Rabba stresses destination while Rav Yosef stresses dissolution. The closing answers qualify the examples.
MODEL: Compare their respective reasons for requiring prior reduction in the sea cases. Treat remoteness and dissolution as independent in testing the explanations.
-/
namespace Talmud.TwoSeaRationales
open Catalog

def test (v : Person) (remote dissolves : Prop) := (v=«rabbah-b-nachmani» ∧ ¬remote) ∨ (v=«rav-yosef-b-chiyya» ∧ ¬dissolves)

def attribution6 : List String := ["וחכ\"א", "מפרר", "וזורה", "וכו':", "איבעיא", "להו", "היכי", "קאמר", "מפרר", "וזורה", "לרוח", "ומפרר", "ומטיל", "לים", "או", "דילמא", "מפרר", "וזורה", "לרוח", "אבל", "מטיל", "לים", "בעיניה", "ותנן", "נמי", "גבי", "ע\"ז", "כי", "האי", "גוונא", "ר'", "יוסי", "אומר", "שוחק", "וזורה", "לרוח", "או", "מטיל", "לים", "ואיבעיא", "להו", "היכי", "קאמר", "שוחק", "וזורה", "לרוח", "ושוחק", "ומטיל", "לים", "או", "דילמא", "שוחק", "וזורה", "לרוח", "אבל", "מטיל", "לים", "בעיניה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution6.drop 30).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem criterion (r d : Prop) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((test «rabbah-b-nachmani» r d ↔ test «rav-yosef-b-chiyya» r d) ↔ (r ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (r d : Prop) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((test «rabbah-b-nachmani» r d ∧ ¬test «rav-yosef-b-chiyya» r d) ↔ (test «rav-yosef-b-chiyya» (¬r) (¬d) ∧ ¬test «rabbah-b-nachmani» (¬r) (¬d))) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.TwoSeaRationales
