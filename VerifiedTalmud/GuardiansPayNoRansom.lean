import VerifiedTalmud.Catalog
/-! 40a:5–6. No ransom. No atonement. -/
namespace Talmud.GuardiansPayNoRansom
open Catalog

def paragraph5 : List String := ["ת\"ר", "אפוטרופסים", "משלמין", "מן", "העלייה", "ואין", "משלמין", "כופר"]
def paragraph6 : List String := ["מאן", "תנא", "כופרא", "כפרה", "ויתמי", "לאו", "בני", "כפרה", "נינהו"]

def words : List String := paragraph5 ++ paragraph6
abbrev ransom4781 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 7 = ["אפוטרופסים", "משלמין", "מן", "העלייה", "ואין", "משלמין", "כופר"]) ∧
    (ransom4781 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["ויתמי", "לאו", "בני", "כפרה", "נינהו"]) ∧
    (ransom4781 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardiansPayNoRansom
