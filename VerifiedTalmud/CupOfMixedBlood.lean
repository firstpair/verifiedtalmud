import VerifiedTalmud.Catalog
/-! 65a:8–9. The flags mark blood that spilled, the cup of mixed blood being sprinkled, and that the blood was first received in a vessel. The cup helps only blood that was received in a vessel. -/
namespace Talmud.CupOfMixedBlood
open Catalog

def paragraph8 : List String := ["רבי", "יהודה", "אומר", "כוס", "היה", "ממלא", "וכו':", "תניא", "רבי", "יהודה", "אומר", "כוס", "היה", "ממלא", "מדם", "התערובות", "שאם", "ישפך", "דמו", "של", "אחד", "מהן", "נמצא", "זה", "מכשירו"]
def paragraph9 : List String := ["אמרו", "לו", "לרבי", "יהודה", "והלא", "לא", "נתקבל", "בכלי", "מנא", "ידעי", "אלא", "הכי", "קאמרי", "ליה", "שמא", "לא", "נתקבל", "בכלי", "אמר", "להן", "אף", "אני", "לא", "אמרתי", "אלא", "בנתקבל", "בכלי"]

def words : List String := paragraph8 ++ paragraph9
abbrev fit (spilled cup received : Bool) := !spilled || (cup && received)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 4 = ["תניא", "רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 9 = ["שאם", "ישפך", "דמו", "של", "אחד", "מהן", "נמצא", "זה", "מכשירו"]) ∧
    (fit true c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 7 = ["אף", "אני", "לא", "אמרתי", "אלא", "בנתקבל", "בכלי"]) ∧
    (fit true c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.CupOfMixedBlood
