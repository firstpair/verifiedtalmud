import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14a:5–8. The first flag marks a loan document, the second an explicit clause. Shmuel explains the Rabbis: its omission is a scribal error. Rava bar Itai challenges this from another ruling of Shmuel. In a loan no one hands over money for nothing; in a sale a buyer may accept land without a guarantee, so the scribe must ask. -/
namespace Talmud.GuaranteeOmittedByTheScribe
open Catalog

def paragraph5 : List String := ["אמר", "שמואל", "מ\"ט", "דרבנן", "סברי", "אחריות", "טעות", "סופר", "הוא"]
def paragraph6 : List String := ["א\"ל", "רבא", "בר", "איתי", "לרב", "אידי", "בר", "אבין", "ומי", "אמר", "שמואל", "הכי", "והאמר", "שמואל", "שבח", "שפר", "ושעבוד", "צריך", "לימלך"]
def paragraph7 : List String := ["לימא", "מאן", "דאמר", "הא", "לא", "אמר", "הא"]
def paragraph8 : List String := ["לא", "קשיא", "כאן", "בשטר", "הלואה", "דלא", "יהיב", "אינש", "זוזי", "בכדי", "כאן", "במקח", "וממכר", "דעביד", "אינש", "דזבין", "ארעא", "ליומיה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev guaranteeImplied (loan written : Bool) := loan || written

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rava-b-itai» then decide ((words.drop 10).take 3 = ["רבא", "בר", "איתי"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava-b-itai» = true ∧
     (words.drop 4).take 5 = ["סברי", "אחריות", "טעות", "סופר", "הוא"]) ∧
    (guaranteeImplied l w = true ↔ (l = true ∨ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava-b-itai» = true ∧
     (words.drop 37).take 11 = ["כאן", "בשטר", "הלואה", "דלא", "יהיב", "אינש", "זוזי", "בכדי", "כאן", "במקח", "וממכר"]) ∧
    (guaranteeImplied true w = true ∧ (guaranteeImplied false w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GuaranteeOmittedByTheScribe
