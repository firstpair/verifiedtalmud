import VerifiedTalmud.Catalog
/-! 18a:14–15. The flags mark the concern for the family’s blemish and that the one compelled is the father. The father is compelled. The flags mark that she was married before and the view in the baraita attributed to Rabbi Shimon. All forbid servitude after marriage; Rabbi Shimon forbids it after servitude as well. He is written in abbreviation and not linked. -/
namespace Talmud.MaidservantNotSoldAgain
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "אביי", "בעל", "כרחיה", "דאב", "משום", "פגם", "משפחה", "אי", "הכי", "עבד", "עברי", "נמי", "נכפינהו", "לבני", "משפחה", "משום", "פגם", "משפחה", "הדר", "אזיל", "ומזבין", "נפשיה"]
def paragraph15 : List String := ["ה\"נ", "הדר", "אזיל", "ומזבין", "לה", "הא", "קתני", "אינה", "נמכרת", "ונשנית", "ומני", "ר\"ש", "היא", "דתניא", "מוכר", "אדם", "את", "בתו", "לאישות", "ושונה", "לשפחות", "ושונה", "לאישות", "אחר", "שפחות", "אבל", "לא", "לשפחות", "אחר", "אישות", "רש\"א", "כשם", "שאין", "אדם", "מוכר", "את", "בתו", "לשפחות", "אחר", "אישות", "כך", "אין", "אדם", "מוכר", "את", "בתו", "לשפחות", "אחר", "שפחות"]

def words : List String := paragraph14 ++ paragraph15
abbrev compelled (familyBlemish isFather : Bool) : Bool := familyBlemish && isFather
abbrev maySellAsMaid (afterMarriage shimonView : Bool) : Bool := !afterMarriage && !shimonView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "אביי", "בעל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 6 = ["בעל", "כרחיה", "דאב", "משום", "פגם", "משפחה"]) ∧
    (compelled true true = true ∧ compelled b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 49).take 5 = ["אבל", "לא", "לשפחות", "אחר", "אישות"]) ∧
    (maySellAsMaid true s = false ∧ maySellAsMaid false false = true ∧ maySellAsMaid false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MaidservantNotSoldAgain
