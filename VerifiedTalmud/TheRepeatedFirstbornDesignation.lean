import VerifiedTalmud.Catalog
/-! 6a:3–5. Restrict the domain to the three listed species. The narrower exclusion rules out a lamb for horses and camels while leaving other means open. The repeated firstborn wording excludes the two other species entirely in this answer. The next question concerns a different use of that repetition. -/
namespace Talmud.TheRepeatedFirstbornDesignation
open Catalog

def paragraph3 : List String := ["כתב", "רחמנא", "פטר", "חמור", "אחרינא", "פטרי", "חמורים", "ולא", "פטרי", "סוסים", "וגמלים", "ואימא", "מעטינהו", "משה", "ולעולם", "בכל", "דבר"]
def paragraph4 : List String := ["א\"כ", "לכתוב", "רחמנא", "פטר", "חמור", "תפדה", "בשה", "וחמור", "תפדה", "בשה", "פטר", "חמור", "תפדה", "בשה", "פטר", "חמור", "תפדה", "בשה", "למה", "לי", "פטרי", "חמורים", "אמרתי", "לך", "ולא", "פטרי", "סוסים", "וגמלים"]
def paragraph5 : List String := ["ותנא", "דידן", "למעוטי", "סוסים", "וגמלים", "מנא", "ליה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
inductive Species where | donkey | horse | camel deriving DecidableEq
open Species
abbrev eligible (narrow lamb : Bool) (s : Species) := s = donkey ∨ (narrow = true ∧ lamb = false)

theorem textualCase (s : Species) :
    ((words.drop 11).take 6 = ["ואימא", "מעטינהו", "משה", "ולעולם", "בכל", "דבר"] ∧
     (words.drop 37).take 8 = ["פטרי", "חמורים", "אמרתי", "לך", "ולא", "פטרי", "סוסים", "וגמלים"]) ∧
    (eligible true true s ↔ eligible false true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) (s : Species) :
    ((words.drop 27).take 8 = ["פטר", "חמור", "תפדה", "בשה", "פטר", "חמור", "תפדה", "בשה"] ∧
     (words.drop 41).take 4 = ["ולא", "פטרי", "סוסים", "וגמלים"]) ∧
    ((eligible true l s ∧ ¬ eligible false l s) ↔ l = false ∧ s ≠ donkey) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.TheRepeatedFirstbornDesignation
