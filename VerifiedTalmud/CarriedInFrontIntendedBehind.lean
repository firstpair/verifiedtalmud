import VerifiedTalmud.Catalog
/-! 92b:2–3. The first flag marks intended carrying in front, the second where it ended up. He intended lesser protection and achieved better; whenever the object ends in front he is liable. -/
namespace Talmud.CarriedInFrontIntendedBehind
open Catalog

def paragraph2 : List String := ["מתני׳", "המתכוין", "להוציא", "לפניו", "ובא", "לו", "לאחריו", "פטור", "לאחריו", "ובא", "לו", "לפניו", "חייב", "באמת", "אמרו", "האשה", "החוגרת", "בסינר", "בין", "מלפניה", "ובין", "מלאחריה", "חייבת", "שכן", "ראוי", "להיות", "חוזר", "רבי", "יהודה", "אומר", "אף", "מקבלי", "פתקין:"]
def paragraph3 : List String := ["גמ׳", "מאי", "שנא", "לפניו", "ובא", "לו", "לאחריו", "דפטור", "דלא", "אתעביד", "מחשבתו", "לאחריו", "ובא", "לו", "לפניו", "נמי", "הא", "לא", "אתעביד", "מחשבתו", "א\"ר", "אלעזר", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו", "אמר", "רבא", "ומאי", "קושיא", "דילמא", "לפניו", "ובא", "לו", "לאחריו", "היינו", "טעמא", "דפטור", "דנתכוון", "לשמירה", "מעולה", "ועלתה", "בידו", "שמירה", "פחותה", "לאחריו", "ובא", "לו", "לפניו", "היינו", "טעמא", "דחייב", "דנתכוון", "לשמירה", "פחותה", "ועלתה", "בידו", "שמירה", "מעולה"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableShift (intendedFront endedFront : Bool) := endedFront || !intendedFront

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 54).take 2 = ["אלעזר", "תברא"]) else
  if p = «rava» then decide ((words.drop 62).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["המתכוין", "להוציא", "לפניו", "ובא", "לו", "לאחריו", "פטור"]) ∧
    (liableShift true false = false ∧ liableShift false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 88).take 7 = ["דנתכוון", "לשמירה", "פחותה", "ועלתה", "בידו", "שמירה", "מעולה"]) ∧
    (liableShift i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.CarriedInFrontIntendedBehind
