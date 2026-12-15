import VerifiedTalmud.Catalog
/-! 26a:24–25. Compare only these two prerequisites, holding all other conditions fixed. Take the individual as target. The suggestion is under consideration, without assuming it succeeds. -/
namespace Talmud.TheCommunityAsASourceForKnowledge
open Catalog

def paragraph24 : List String := ["נכתוב", "גבי", "צבור", "יחיד", "ונשיא", "מינה", "איכא", "למיפרך", "מה", "לצבור", "שכן", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה"]
def paragraph25 : List String := ["מחדא", "ידיעה", "לא", "אתיא", "תיתי", "חדא", "ידיעה", "מתרתי", "לא", "נכתוב", "ידיעה", "גבי", "יחיד", "ותיתי", "מנשיא", "וצבור"]

def words : List String := paragraph24 ++ paragraph25
abbrev communal (ruling act : Bool) := ruling && act
inductive Source where | individual | leader | community deriving DecidableEq
abbrev proposed := [Source.leader,.community]

theorem textualCase (r a : Bool) :
    ((words.drop 8).take 12 = ["מה", "לצבור", "שכן", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה"]) ∧
    (communal r a ≠ a ↔ r = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (s : Source) :
    ((words.drop 20).take 8 = ["מחדא", "ידיעה", "לא", "אתיא", "תיתי", "חדא", "ידיעה", "מתרתי"] ∧
     (words.drop 28).take 8 = ["לא", "נכתוב", "ידיעה", "גבי", "יחיד", "ותיתי", "מנשיא", "וצבור"]) ∧
    (s ∈ proposed ↔ s ≠ .individual) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheCommunityAsASourceForKnowledge
