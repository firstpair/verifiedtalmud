import VerifiedTalmud.Catalog
/-! 56b:8–11. The argument distinguishes available cues from attention to them. Treat the proposed lapse of attention as common to every cue. Hold the stated color distinction fixed. With that cue present, neither labeling nor the volume difference alters the attention requirement. -/
namespace Talmud.LabelsAndAttentionOnYomKippur
open Catalog

def paragraph8 : List String := ["והשתא", "דאמרינן", "לרבי", "יהודה", "אין", "ברירה", "הא", "כתיבה", "אית", "ליה", "יום", "הכפורים", "נמי", "נעביד", "תרי", "ונכתוב", "עלייהו"]
def paragraph9 : List String := ["משום", "חולשא", "דכהן", "גדול", "לאו", "אדעתיה", "דאי", "לא", "תימא", "הכי", "בלא", "כתיבה", "נמי", "האי", "נפיש", "והאי", "זוטר"]
def paragraph10 : List String := ["וכי", "תימא", "לא", "מקביל", "ליה", "כוליה", "והאמר", "רב", "יהודה", "השוחט", "צריך", "שיקבל", "את", "כל", "דמו", "של", "פר", "שנאמר", "(ויקרא", "ד,", "ז)", "ואת", "כל", "דם", "הפר", "ישפוך", "אל", "יסוד", "המזבח"]
def paragraph11 : List String := ["וכי", "תימא", "דילמא", "משתפיך", "מיניה", "האי", "חיור", "והאי", "סומק", "אלא", "משום", "חולשא", "דכ\"ג", "לאו", "אדעתיה", "הכא", "נמי", "משום", "חולשא", "דכהן", "גדול", "לאו", "אדעתיה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev noticed (attentive label volume color : Bool) := attentive && (label || volume || color)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["לרבי", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 40).take 3 = ["והאמר", "רב", "יהודה"]) else
  false

theorem textualCase (l v c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["הא", "כתיבה", "אית", "ליה"] ∧
     (words.drop 17).take 6 = ["משום", "חולשא", "דכהן", "גדול", "לאו", "אדעתיה"] ∧
     (words.drop 30).take 4 = ["האי", "נפיש", "והאי", "זוטר"]) ∧
    (noticed false l v c = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> cases c <;> decide

theorem consequence (a l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 44).take 7 = ["צריך", "שיקבל", "את", "כל", "דמו", "של", "פר"] ∧
     (words.drop 65).take 7 = ["דילמא", "משתפיך", "מיניה", "האי", "חיור", "והאי", "סומק"]) ∧
    (noticed a l false true = a ∧ noticed a l true true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.LabelsAndAttentionOnYomKippur
