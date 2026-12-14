import VerifiedTalmud.Catalog
/-! 62a:13–14. Count two of conversion, two of emancipation, two of death and one of the levirate release. Remove the two conversion clauses from the seven. The answer cited from Rabbi Yoḥanan places conversion too outside his power. -/
namespace Talmud.BetrothalAfterFutureEvents
open Catalog

def paragraph13 : List String := ["איתיביה", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאתגייר", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "לאחר", "שתמות", "אחותיך", "לאחר", "שיחלוץ", "ליך", "יבמיך", "אינה", "מקודשת"]
def paragraph14 : List String := ["בשלמא", "כולהו", "לאו", "בידו", "אלא", "גר", "הוי", "בידו", "גר", "נמי", "לאו", "בידו", "דאמר", "רבי", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 41).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 20 = ["לאחר", "שאתגייר", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "לאחר", "שתמות", "אחותיך", "לאחר", "שיחלוץ", "ליך", "יבמיך", "אינה", "מקודשת"]) ∧
    (a = 2 → b = 2 → c = 2 → d = 1 → a + b + c + d = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t g : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 8 = ["בשלמא", "כולהו", "לאו", "בידו", "אלא", "גר", "הוי", "בידו"]) ∧
    (t = 7 → g = 2 → t - g = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetrothalAfterFutureEvents
