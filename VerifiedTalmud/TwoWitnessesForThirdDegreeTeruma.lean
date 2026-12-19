import VerifiedTalmud.Catalog
/-! 29b:1–5. Compare the stated immersed person and the earthenware vessel. The first feature is having members of the class that can be primary sources. The second is the airspace rule and the last disqualification of teruma. The immersed person lacks the vessel’s airspace feature. Intersect the rows to isolate disqualification of teruma, the common result used for the proposed inference about a second-degree loaf. -/
namespace Talmud.TwoWitnessesForThirdDegreeTeruma
open Catalog

def paragraph1 : List String := ["מטבול", "יום", "דשרץ"]
def paragraph2 : List String := ["מה", "לטבול", "יום", "דשרץ", "שכן", "במינו", "אב", "הטומאה"]
def paragraph3 : List String := ["כלי", "חרש", "יוכיח"]
def paragraph4 : List String := ["מה", "לכלי", "חרש", "שכן", "מטמא", "מאוירו"]
def paragraph5 : List String := ["טבול", "יום", "יוכיח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def context29ap15 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מן", "התורה", "אין", "לו", "מדין", "קל", "וחומר", "יש", "לו", "ומה", "טבול", "יום", "שמותר", "בחולין", "פוסל", "בתרומה", "ככר", "שני", "שפסול", "בחולין", "אינו", "דין", "שיעשה", "שלישי", "בתרומה"]
def context29bp6 : List String := ["וחוזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שמותרין", "בחולין", "ופוסלין", "בתרומה", "כל", "שכן", "ככר", "שני", "שפוסל", "בחולין", "דפוסל", "בתרומה"]
def features (vessel : Bool) :=
  (!vessel, vessel, true)
def common (left right : Bool) := left && right

theorem textualCase (v : Bool) :
    ((words.drop 0).take 3 = ["מטבול", "יום", "דשרץ"] ∧
     (words.drop 7).take 4 = ["שכן", "במינו", "אב", "הטומאה"] ∧
     (words.drop 11).take 3 = ["כלי", "חרש", "יוכיח"]) ∧
    (((context29ap15.drop 21).take 9 = ["ככר", "שני", "שפסול", "בחולין", "אינו", "דין", "שיעשה", "שלישי", "בתרומה"]) ∧ ((features v).1 = false ↔ v = true ∧ (features v).2.2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    ((words.drop 17).take 3 = ["שכן", "מטמא", "מאוירו"] ∧
     (words.drop 20).take 3 = ["טבול", "יום", "יוכיח"]) ∧
    (((context29ap15.drop 21).take 9 = ["ככר", "שני", "שפסול", "בחולין", "אינו", "דין", "שיעשה", "שלישי", "בתרומה"] ∧ (context29bp6.drop 15).take 4 = ["שמותרין", "בחולין", "ופוסלין", "בתרומה"]) ∧ (common (features false).1 (features true).1 = false ∧ common (features false).2.1 (features true).2.1 = false ∧ common (features false).2.2 (features true).2.2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWitnessesForThirdDegreeTeruma
