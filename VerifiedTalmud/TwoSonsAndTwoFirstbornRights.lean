import VerifiedTalmud.Catalog
/-! 47b:11–14. In this pair the elder is his father’s first son and the younger first opens the womb. Order each pair as inheritance then redemption. Restrict the comparison to the caesarean birth and its successor. The joint status after the miscarriages in the opening paragraph lies outside this pair. -/
namespace Talmud.TwoSonsAndTwoFirstbornRights
open Catalog

def paragraph11 : List String := ["מתני׳", "אי", "זהו", "בכור", "לנחלה", "ולכהן", "המפלת", "שפיר", "מלא", "מים", "מלא", "דם", "מלא", "גנינין", "המפלת", "כמין", "דגים", "וחגבים", "שקצים", "ורמשים", "והמפלת", "ליום", "ארבעים", "הבא", "אחריהם", "בכור", "לנחלה", "ולכהן"]
def paragraph12 : List String := ["יוצא", "דופן", "והבא", "אחריו", "שניהן", "אינן", "בכור", "לא", "לנחלה", "ולא", "לכהן", "ר\"ש", "אומר", "הראשון", "לנחלה", "והשני", "לחמש", "סלעים:"]
def paragraph13 : List String := ["גמ׳", "ראשון", "לנחלה", "לא", "(דברים", "כא,", "טו)", "וילדו", "לו", "בעינן", "לחמש", "סלעים", "נמי", "לא", "(שמות", "יג,", "יב)", "פטר", "רחם", "בעינן"]
def paragraph14 : List String := ["שני", "לנחלה", "לא", "(דברים", "כא,", "יז)", "ראשית", "אונו", "בעינן", "לחמש", "סלעים", "נמי", "לא", "קסבר", "בכור", "לדבר", "אחד", "לא", "הוי", "בכור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev teacher := «shimon-bar-yochai»
abbrev rights (shimon second : Bool) := (shimon && !second, shimon && second)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 11 = ["יוצא", "דופן", "והבא", "אחריו", "שניהן", "אינן", "בכור", "לא", "לנחלה", "ולא", "לכהן"] ∧
     (words.drop 39).take 7 = ["ר\"ש", "אומר", "הראשון", "לנחלה", "והשני", "לחמש", "סלעים:"]) ∧
    (teacher = «shimon-bar-yochai» ∧ rights false s = (false,false) ∧ rights true s = (!s,s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 53).take 3 = ["וילדו", "לו", "בעינן"] ∧
     (words.drop 63).take 3 = ["פטר", "רחם", "בעינן"] ∧
     (words.drop 72).take 3 = ["ראשית", "אונו", "בעינן"] ∧
     (words.drop 80).take 6 = ["בכור", "לדבר", "אחד", "לא", "הוי", "בכור"]) ∧
    (rights r s ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.TwoSonsAndTwoFirstbornRights
