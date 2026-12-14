import VerifiedTalmud.Catalog
/-! 86b:2–3. Refined means clean, and Rabbi Yehuda explains pounded as crushed. The first flag says the oil is for the lamp. A verse mentions pounded oil with the meal offering. The lamp is singled out only to spare expense, so any grade serves the meal offering. -/
namespace Talmud.PureAndPoundedOil
open Catalog

def paragraph2 : List String := ["אף", "[כל]", "המנחות", "היו", "בדין", "[וכו']:", "תנו", "רבנן", "(שמות", "כז,", "כ)", "זך", "אין", "זך", "אלא", "נקי", "רבי", "יהודה", "אומר", "כתית", "אין", "כתית", "אלא", "כתוש"]
def paragraph3 : List String := ["יכול", "יהא", "זך", "כתית", "פסול", "למנחות", "תלמוד", "לאמר", "(שמות", "כט,", "מ)", "ועשרון", "סולת", "בלול", "בשמן", "כתית", "אם", "כן", "מה", "תלמוד", "לאמר", "למאור", "אלא", "מפני", "החיסכון"]

def words : List String := paragraph2 ++ paragraph3
abbrev oilAccepted (forLamp refinedPounded : Bool) := !forLamp || refinedPounded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["זך", "אין", "זך", "אלא", "נקי"]) ∧
    (oilAccepted true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["יכול", "יהא", "זך", "כתית", "פסול", "למנחות"]) ∧
    (oilAccepted false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PureAndPoundedOil
