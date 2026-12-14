import VerifiedTalmud.Catalog
/-! 5b:14–16. A woman may bring the bill of divorce. The first view fears that the two receiving it would count her as a third judge; the other holds people know she cannot be one. The flags mark that the declaration was made and that the woman remarried. Without it she must leave and the child is a mamzer. The baraita is cited in support of Rabbi Yoḥanan. -/
namespace Talmud.WomanBearerAndTheThree
open Catalog

def paragraph14 : List String := ["אלא", "הכא", "בהא", "קמיפלגי", "דמר", "סבר", "כיון", "דאשה", "כשירה", "להביא", "את", "הגט", "זמנין", "דמייתא", "ליה", "איתתא", "וסמכי", "עלה"]
def paragraph15 : List String := ["ואידך", "אשה", "מידע", "ידעי", "ולא", "סמכי", "עלה"]
def paragraph16 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "המביא", "גט", "ממדינת", "הים", "ונתנו", "לה", "ולא", "אמר", "לה", "בפני", "נכתב", "ובפני", "נחתם", "יוציא", "והולד", "ממזר", "דברי", "רבי", "מאיר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev needThree (womanMayBring reliedOnAsJudge : Bool) := womanMayBring && reliedOnAsJudge
abbrev childMamzer (declared remarried : Bool) := !declared && remarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 3 = ["כוותיה", "דרבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 45).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["זמנין", "דמייתא", "ליה", "איתתא", "וסמכי", "עלה"]) ∧
    (needThree true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 13 = ["ולא", "אמר", "לה", "בפני", "נכתב", "ובפני", "נחתם", "יוציא", "והולד", "ממזר", "דברי", "רבי", "מאיר"]) ∧
    (childMamzer d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WomanBearerAndTheThree
