import VerifiedTalmud.Catalog
/-! 91b:15–17. Fix the concession to save the owner time. Vary the underlying entitlement. In the disputed walk both work status and cross-vine access are needed. Compare the two premises. -/
namespace Talmud.WalkingBetweenVineRows
open Catalog

def paragraph15 : List String := ["תא", "שמע", "וכולם", "לא", "אמרו", "אלא", "בשעת", "מלאכה", "אבל", "מפני", "השב", "אבידה", "לבעלים", "אמרו", "פועלים", "אוכלים", "בהליכתן", "מאומן", "לאומן", "ובחזירתן", "מן", "הגת"]
def paragraph16 : List String := ["סברוה", "מהלך", "כעושה", "מעשה", "דמי", "ומשום", "השב", "אבידה", "לבעלים", "הוא", "דאכיל", "מדאורייתא", "לא", "אכיל", "אלמא", "עושה", "בגפן", "זה", "אינו", "אוכל", "בגפן", "אחר"]
def paragraph17 : List String := ["לא", "לעולם", "אימא", "לך", "עושה", "בגפן", "זה", "אוכל", "בגפן", "אחר", "ומהלך", "לאו", "כעושה", "מעשה", "דמי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev byLaw (walkingCounts otherVine : Bool) := walkingCounts && otherVine
abbrev canEat (law concession : Bool) := law || concession

theorem textualCase (l : Bool) :
    ((words.drop 9).take 10 = ["מפני", "השב", "אבידה", "לבעלים", "אמרו", "פועלים", "אוכלים", "בהליכתן", "מאומן", "לאומן"]) ∧
    (canEat l true = true ∧ canEat l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (v : Bool) :
    ((words.drop 23).take 4 = ["מהלך", "כעושה", "מעשה", "דמי"] ∧
     (words.drop 54).take 5 = ["ומהלך", "לאו", "כעושה", "מעשה", "דמי"]) ∧
    ((byLaw true v = false ↔ v = false) ∧ byLaw false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WalkingBetweenVineRows
