import VerifiedTalmud.Catalog
/-! 90a:13–14. The first flag marks a rapist who married her, the second that he divorced her. He is told to take her back. The first flag marks the intent to divorce, the second that she still lives with him and serves him. With both, the verse “devise not evil against your neighbor” applies. -/
namespace Talmud.PlottingDivorceWhileShelters
open Catalog

def paragraph13 : List String := ["א\"ל", "מדגלי", "רחמנא", "גבי", "אונס", "(דברים", "כב,", "יט)", "לא", "יוכל", "לשלחה", "כל", "ימיו", "כל", "ימיו", "בעמוד", "והחזיר", "קאי", "התם", "הוא", "דגלי", "רחמנא", "אבל", "הכא", "מאי", "דעבד", "עבד"]
def paragraph14 : List String := ["א\"ל", "רב", "משרשיא", "לרבא", "אם", "לבו", "לגרשה", "והיא", "יושבת", "תחתיו", "ומשמשתו", "מהו", "קרי", "עליה", "(משלי", "ג,", "כט)", "אל", "תחרש", "על", "רעך", "רעה", "והוא", "יושב", "לבטח", "אתך"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustRemarry (rapist divorced : Bool) := rapist && divorced
abbrev condemned (intendsDivorce stillLivesWith : Bool) := intendsDivorce && stillLivesWith

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 28).take 3 = ["רב", "משרשיא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["משרשיא", "לרבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["כל", "ימיו", "בעמוד", "והחזיר", "קאי"]) ∧
    (mustRemarry true true = true ∧ mustRemarry false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 9 = ["אל", "תחרש", "על", "רעך", "רעה", "והוא", "יושב", "לבטח", "אתך"]) ∧
    (condemned true true = true ∧ condemned i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PlottingDivorceWhileShelters
