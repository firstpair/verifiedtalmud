import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 38b:8-9. Rabba reports emancipation upon consecration and Rav Yosef upon abandonment. The Gemara extends the former a fortiori.
MODEL: The latter report leaves the monetary interpretation open. Encode commitments alone.
-/
namespace Talmud.EmancipationImplication
open Catalog

def test (v : Person) (dedicated abandoned : Prop) := abandoned ∧ (v=«rav-yosef-b-chiyya» ∨ dedicated)

def attribution8 : List String := ["אמר", "רבה", "אמר", "רב", "המקדיש", "עבדו", "יצא", "לחירות", "מאי", "טעמא", "גופיה", "לא", "קדיש", "לדמי", "לא", "קאמר", "דליהוי", "(דברים", "יד,", "ב)", "עם", "קדוש", "קאמר"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution8.drop 2).take 2 = ["אמר", "רב"]) else
  false

theorem gap (d a : Prop) :
    (participant «rav» = true) ∧
    ((test «rav-yosef-b-chiyya» d a ∧ ¬test «rabbah-b-nachmani» d a) ↔ a ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem forcing (d a : Prop) (h : test «rav-yosef-b-chiyya» d a) :
    (participant «rav» = true) ∧
    (test «rabbah-b-nachmani» d a ↔ (a → d)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.EmancipationImplication
