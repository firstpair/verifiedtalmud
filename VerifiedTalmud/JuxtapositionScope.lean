import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 4a:4-9. Rav Yosef cites Rabbi Yehuda to distinguish Deuteronomy from general reliance on juxtaposition.
MODEL: Test the availability of this interpretive route alone, assuming an actual qualifying juxtaposition is needed.
-/
namespace Talmud.JuxtapositionScope
open Catalog

def test (v : Person) (general deuteronomy adjacent : Prop) := v=«rav-yosef-b-chiyya» ∧ adjacent ∧ (general ∨ deuteronomy)

def attribution5 : List String := ["ובעלמא", "מנלן", "דלא", "דריש", "דתניא", "בן", "עזאי", "אומר", "נאמר", "(שמות", "כב,", "יז)", "מכשפה", "לא", "תחיה", "ונאמר", "כל", "שוכב", "עם", "בהמה", "מות", "יומת", "סמכו", "ענין", "לו", "מה", "שוכב", "עם", "בהמה", "בסקילה", "אף", "מכשפה", "בסקילה"]
def attribution8 : List String := ["ובמשנה", "תורה", "מנלן", "דדריש", "דתנן", "נושא", "אדם", "אנוסת", "אביו", "ומפותת", "אביו", "אנוסת", "בנו", "ומפותת", "בנו", "רבי", "יהודה", "אוסר", "באנוסת", "אביו", "ומפותת", "אביו"]
def attribution9 : List String := ["ואמר", "רב", "גידל", "אמר", "רב", "מ\"ט", "דרבי", "יהודה", "דכתיב", "(דברים", "כג,", "א)", "לא", "יקח", "איש", "את", "אשת", "אביו", "ולא", "יגלה", "כנף", "אביו", "כנף", "שראה", "אביו", "לא", "יגלה"]

def participant (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((attribution5.drop 5).take 3 = ["בן", "עזאי", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution8.drop 15).take 3 = ["רבי", "יהודה", "אוסר"]) else
  if p = «rav-giddel» then decide ((attribution9.drop 0).take 3 = ["ואמר", "רב", "גידל"]) else
  if p = «rav» then decide ((attribution9.drop 3).take 3 = ["אמר", "רב", "מ\"ט"]) else
  false

theorem criterion (g a d : Prop) :
    (participant «shimon-b-azzai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-giddel» = true ∧
     participant «rav» = true) ∧
    (test «rav-yosef-b-chiyya» g d a ∧ ¬test «rav-yosef-b-chiyya» g False a ↔ a ∧ d ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (g a d : Prop) :
    (participant «shimon-b-azzai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-giddel» = true ∧
     participant «rav» = true) ∧
    ((test «rav-yosef-b-chiyya» g d a ↔ test «rav-yosef-b-chiyya» (¬g) d a) ↔ ¬a ∨ d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.JuxtapositionScope
