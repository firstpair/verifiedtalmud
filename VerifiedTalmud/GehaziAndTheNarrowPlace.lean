import VerifiedTalmud.Catalog
/-! 107b:6–7. The first flag marks a magnet, the second Jeroboam’s calf. He hung a magnet on the calf of Jeroboam son of Nebat so that it stood between heaven and earth. The first flag marks that Gehazi had left, the second that disciples came. The place became too narrow only after he left, so until then they had not come. -/
namespace Talmud.GehaziAndTheNarrowPlace
open Catalog

def paragraph6 : List String := ["מאי", "עבד", "איכא", "דאמרי", "אבן", "שואבת", "תלה", "לחטאת", "ירבעם", "והעמידה", "בין", "שמים", "לארץ", "ואיכא", "דאמרי", "שם", "חקק", "בפיה", "והיתה", "מכרזת", "ואומרת", "אנכי", "ולא", "יהיה", "לך"]
def paragraph7 : List String := ["וא\"ד", "רבנן", "דחה", "מקמיה", "שנאמר", "(מלכים", "ב", "ו,", "א)", "ויאמרו", "בני", "הנביאים", "אל", "אלישע", "הנה", "[נא]", "המקום", "אשר", "אנחנו", "יושבים", "שם", "לפניך", "צר", "ממנו", "מכלל", "דעד", "השתא", "לא", "הוו", "(פיישי)", "[צר]"]

def words : List String := paragraph6 ++ paragraph7
abbrev suspended (magnet calf : Bool) : Bool := magnet && calf
abbrev tooNarrowNow (gehaziGone disciplesCame : Bool) : Bool := gehaziGone && disciplesCame

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 8).take 1 = ["ירבעם"]) else
  if p = «elisha» then decide ((words.drop 38).take 1 = ["אלישע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 4).take 5 = ["אבן", "שואבת", "תלה", "לחטאת", "ירבעם"]) ∧
    (suspended true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 47).take 6 = ["צר", "ממנו", "מכלל", "דעד", "השתא", "לא"]) ∧
    (tooNarrowNow true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GehaziAndTheNarrowPlace
