import VerifiedTalmud.Catalog
/-! 16a:6–8. Mourner. Cycle. -/
namespace Talmud.MournerProvesInstead
open Catalog

def paragraph6 : List String := ["איכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרו", "בבמה"]
def paragraph7 : List String := ["לא", "תימא", "טמא", "יוכיח", "אלא", "אימא", "אונן", "יוכיח", "מה", "לאונן", "שכן", "אסור", "במעשר", "[בעל", "מום]", "יוכיח"]
def paragraph8 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שמוזהרין", "כו'"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev cycle5251 : Bool := true

theorem textualCase  :
    ((words.drop 14).take 4 = ["אלא", "אימא", "אונן", "יוכיח"]) ∧
    (cycle5251 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 2 = ["וחזר", "הדין"]) ∧
    (cycle5251 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerProvesInstead
