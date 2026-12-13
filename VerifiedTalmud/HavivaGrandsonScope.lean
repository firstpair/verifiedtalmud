import VerifiedTalmud.Catalog
/-! 143b:7. Restrict the candidates to the son and grandson. Test inclusion only, without computing shares. Take permission under the vow to imply exclusion from the word sons, as in the supporting argument. -/
namespace Talmud.HavivaGrandsonScope
open Catalog

def words : List String := ["ההוא", "דאמר", "להו", "נכסאי", "לבנאי", "הוה", "ליה", "ברא", "ובר", "ברא", "קרו", "אינשי", "לבר", "ברא", "ברא", "או", "לא", "רב", "חביבא", "אמר", "קרו", "אינשי", "לבר", "ברא", "ברא", "מר", "בר", "רב", "אשי", "אמר", "לא", "קרו", "אינשי", "לבר", "ברא", "ברא", "תניא", "כוותיה", "דמר", "בר", "רב", "אשי", "המודר", "הנאה", "מבנים", "מותר", "בבני", "בנים:"]

def included (p : Person) (grandson : Bool) := grandson = false ∨ p = «rav-haviva»

def inPassage (p : Person) : Bool :=
  if p = «rav-haviva» then decide ((words.drop 18).take 1 = ["חביבא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 28).take 1 = ["אשי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-haviva» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 17).take 8 = ["רב", "חביבא", "אמר", "קרו", "אינשי", "לבר", "ברא", "ברא"] ∧
     (words.drop 25).take 11 = ["מר", "בר", "רב", "אשי", "אמר", "לא", "קרו", "אינשי", "לבר", "ברא", "ברא"]) ∧
    ((included «rav-haviva» g ↔ included «mar-b-rav-ashi» g) ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> simp [included] <;> decide

theorem consequence (p : Person) :
    (inPassage «rav-haviva» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 42).take 6 = ["המודר", "הנאה", "מבנים", "מותר", "בבני", "בנים:"]) ∧
    ((p = «rav-haviva» ∨ p = «mar-b-rav-ashi») → (¬ included p true ↔ p = «mar-b-rav-ashi»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) <;> simp [included] <;> decide

end Talmud.HavivaGrandsonScope
