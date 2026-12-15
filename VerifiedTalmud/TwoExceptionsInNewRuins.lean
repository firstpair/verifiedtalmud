import VerifiedTalmud.Catalog
/-! 3b:6–9. Fix recent ruins and vary whether the site is a haunt. Exclude collapse by recency and suspicion by location. -/
namespace Talmud.TwoExceptionsInNewRuins
open Catalog

def paragraph6 : List String := ["מפני", "המזיקין", "ותיפוק", "ליה", "מפני", "חשד", "ומפולת"]
def paragraph7 : List String := ["בחורבה", "חדתי", "ובתרי", "וכשרי"]
def paragraph8 : List String := ["אי", "בתרי", "מזיקין", "נמי", "ליכא"]
def paragraph9 : List String := ["במקומן", "חיישינן", "ואי", "בעית", "אימא", "לעולם", "בחד", "ובחורבה", "חדתי", "דקאי", "בדברא", "דהתם", "משום", "חשד", "ליכא", "דהא", "אשה", "בדברא", "לא", "שכיחא", "ומשום", "מזיקין", "איכא:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev danger (two haunt : Bool) := !two || haunt
abbrev suspicion (uprightPair country : Bool) := !uprightPair && !country

theorem textualCase (h : Bool) :
    ((words.drop 7).take 4 = ["בחורבה", "חדתי", "ובתרי", "וכשרי"] ∧
     (words.drop 16).take 2 = ["במקומן", "חיישינן"]) ∧
    (suspicion true false = false ∧ (danger true h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 22).take 5 = ["בחד", "ובחורבה", "חדתי", "דקאי", "בדברא"] ∧
     (words.drop 28).take 3 = ["משום", "חשד", "ליכא"] ∧
     (words.drop 36).take 3 = ["ומשום", "מזיקין", "איכא:"]) ∧
    (suspicion false true = false ∧ danger false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoExceptionsInNewRuins
