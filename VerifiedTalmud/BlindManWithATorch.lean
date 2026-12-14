import VerifiedTalmud.Catalog
/-! 24b:6–7. The first flag marks the torch in his hand, the second that people see him. Rabbi Yosei’s story supports the Rabbis against Rabbi Yehuda. Pits, thorns and thistles, one each. -/
namespace Talmud.BlindManWithATorch
open Catalog

def paragraph6 : List String := ["ורבנן", "אית", "ליה", "הנאה", "כרבי", "יוסי", "דתניא", "א\"ר", "יוסי", "כל", "ימי", "הייתי", "מצטער", "על", "מקרא", "זה", "(דברים", "כח,", "כט)", "והיית", "ממשש", "בצהרים", "כאשר", "ימשש", "העור", "באפלה", "וכי", "מה", "אכפת", "ליה", "לעור", "בין", "אפילה", "לאורה"]
def paragraph7 : List String := ["עד", "שבא", "מעשה", "לידי", "פעם", "אחת", "הייתי", "מהלך", "באישון", "לילה", "ואפלה", "וראיתי", "סומא", "שהיה", "מהלך", "בדרך", "ואבוקה", "בידו", "אמרתי", "לו", "בני", "אבוקה", "זו", "למה", "לך", "אמר", "לי", "כל", "זמן", "שאבוקה", "בידי", "בני", "אדם", "רואין", "אותי", "ומצילין", "אותי", "מן", "הפחתין", "ומן", "הקוצין", "ומן", "הברקנין:"]

def words : List String := paragraph6 ++ paragraph7
abbrev benefitsFromLight (torch othersSee : Bool) := torch && othersSee
abbrev dangers (pits thorns thistles : Nat) : Nat := pits + thorns + thistles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 3 = ["א\"ר", "יוסי", "כל"]) else
  false

theorem textualCase (o t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 61).take 8 = ["כל", "זמן", "שאבוקה", "בידי", "בני", "אדם", "רואין", "אותי"]) ∧
    (benefitsFromLight true true = true ∧ benefitsFromLight false o = false ∧ benefitsFromLight t false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 69).take 8 = ["ומצילין", "אותי", "מן", "הפחתין", "ומן", "הקוצין", "ומן", "הברקנין:"]) ∧
    (a = 1 → b = 1 → c = 1 → dangers a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold dangers
  omega

end Talmud.BlindManWithATorch
