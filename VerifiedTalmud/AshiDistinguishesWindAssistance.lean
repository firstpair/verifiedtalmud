import VerifiedTalmud.Catalog
/-! 60a:7. For the completed winnowing in Rav Ashi’s comparison, planned work supplies the relevant element despite wind assistance. In the damages example the cause is classified as indirect. The comparison holds that fact fixed. -/
namespace Talmud.AshiDistinguishesWindAssistance
open Catalog

def words : List String := ["רב", "אשי", "אמר", "כי", "אמרינן", "זורה", "ורוח", "מסייעתו", "ה\"מ", "לענין", "שבת", "דמלאכת", "מחשבת", "אסרה", "תורה", "אבל", "הכא", "גרמא", "בעלמא", "הוא", "וגרמא", "בנזקין", "פטור:"]

abbrev liability (shabbat planned direct : Bool) := if shabbat then planned else direct

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 3 = ["זורה", "ורוח", "מסייעתו"] ∧
     (words.drop 11).take 4 = ["דמלאכת", "מחשבת", "אסרה", "תורה"]) ∧
    (liability true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 8 = ["אבל", "הכא", "גרמא", "בעלמא", "הוא", "וגרמא", "בנזקין", "פטור:"]) ∧
    (liability false p false = false ∧ liability true p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AshiDistinguishesWindAssistance
