import VerifiedTalmud.Catalog
/-! 37b:7–9. The Gemara infers that monetary cases accept conjecture, as Rabbi Aḥa taught of a biting camel found beside a dead one. This tanna has no catalog entry of his own, so he is not linked. The flags mark a capital case and Rabbi Aḥa’s view. Hearsay is invalid in monetary cases too, yet the court warns about it in capital cases, so the inference fails. The flags mark the warning in capital cases and invalidity in monetary cases. -/
namespace Talmud.CamelKilledBesideTheBitingCamel
open Catalog

def paragraph7 : List String := ["מאומד", "וכו':", "בדיני", "נפשות", "הוא", "דלא", "אמדינן", "הא", "בדיני", "ממונות", "אמדינן", "כמאן", "כר'", "אחא", "דתניא", "ר'", "אחא", "אומר", "גמל", "האוחר", "בין", "הגמלים", "ונמצא", "גמל", "הרוג", "בצידו", "בידוע", "שזה", "הרגו"]
def paragraph8 : List String := ["וליטעמיך", "עד", "מפי", "עד", "דקתני", "בדיני", "נפשות", "הוא", "דלא", "אמרינן", "הא", "בדיני", "ממונות", "אמרינן", "והתנן", "אם", "אמר", "הוא", "אמר", "לי", "שאני", "חייב", "לו", "איש", "פלוני", "אמר", "לי", "שהוא", "חייב", "לו", "לא", "אמר", "כלום", "עד", "שיאמר", "בפנינו", "הודה", "לו", "שהוא", "חייב", "לו", "מאתים", "זוז"]
def paragraph9 : List String := ["אלמא", "אף", "על", "גב", "דפסילי", "בדיני", "ממונות", "אמרינן", "להו", "בדיני", "נפשות", "הכא", "נמי", "אף", "על", "גב", "דפסילי", "בדיני", "ממונות", "אמרינן", "להו", "בדיני", "נפשות:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev conjectureAccepted (capitalCase ahaView : Bool) := !capitalCase && ahaView
abbrev inferMoneyAccepts (warnedInCapital invalidInMoney : Bool) := warnedInCapital && !invalidInMoney

theorem textualCase (a : Bool) :
    ((words.drop 26).take 3 = ["בידוע", "שזה", "הרגו"]) ∧
    (conjectureAccepted false true = true ∧ conjectureAccepted true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    ((words.drop 73).take 10 = ["אף", "על", "גב", "דפסילי", "בדיני", "ממונות", "אמרינן", "להו", "בדיני", "נפשות"]) ∧
    (inferMoneyAccepts w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CamelKilledBesideTheBitingCamel
