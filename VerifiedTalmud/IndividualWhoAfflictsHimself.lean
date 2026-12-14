import VerifiedTalmud.Catalog
/-! 22b:10–11. The first flag marks Rabbi Yosei’s view and the second one of the dangers listed in the baraita. The flags mark that he comes to need other people and that they have mercy on him. -/
namespace Talmud.IndividualWhoAfflictsHimself
open Catalog

def paragraph10 : List String := ["על", "אלו", "מתריעין", "בשבת", "כו':", "תנו", "רבנן", "עיר", "שהקיפוה", "נכרים", "או", "נהר", "ואחד", "ספינה", "המיטרפת", "בים", "ואחד", "יחיד", "שנרדף", "מפני", "נכרים", "או", "מפני", "לסטין", "ומפני", "רוח", "רעה", "על", "כולן", "יחיד", "רשאי", "לסגף", "את", "עצמו", "בתענית"]
def paragraph11 : List String := ["רבי", "יוסי", "אומר", "אין", "היחיד", "רשאי", "לסגף", "את", "עצמו", "בתענית", "שמא", "יצטרך", "לבריות", "ואין", "הבריות", "מרחמות", "עליו", "אמר", "רב", "יהודה", "אמר", "רב", "מ\"ט", "דרבי", "יוסי", "דכתיב", "(בראשית", "ב,", "ז)", "ויהי", "האדם", "לנפש", "חיה", "נשמה", "שנתתי", "בך", "החייה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (yoseView inDanger : Bool) := !yoseView && inDanger
abbrev atRisk (needsOthers othersMerciful : Bool) := needsOthers && !othersMerciful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 5 = ["רבי", "יוסי", "אומר", "אין", "היחיד"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 52).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 52).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (y d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 8 = ["על", "כולן", "יחיד", "רשאי", "לסגף", "את", "עצמו", "בתענית"]) ∧
    (permitted y d = true ↔ (y = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases d <;> decide

theorem consequence (n m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 7 = ["שמא", "יצטרך", "לבריות", "ואין", "הבריות", "מרחמות", "עליו"]) ∧
    (atRisk n m = true ↔ (n = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

end Talmud.IndividualWhoAfflictsHimself
