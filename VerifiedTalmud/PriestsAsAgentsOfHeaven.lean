import VerifiedTalmud.Catalog
/-! 36a:3–4. The flag says whether priests are agents of Heaven. The owner could object. -/
namespace Talmud.PriestsAsAgentsOfHeaven
open Catalog

def paragraph3 : List String := ["תנן", "(משנה", "גיטין", "ה,", "ד)", "הכהנים", "שפיגלו", "במקדש", "מזידין", "חייבין", "הא", "שוגגין", "פטורין", "אלא", "שפיגולן", "פיגול"]
def paragraph4 : List String := ["אי", "אמרת", "בשלמא", "שלוחי", "דשמיא", "הוו", "היינו", "שפיגולן", "פיגול", "אלא", "אי", "אמרת", "שלוחי", "דידן", "הוו", "אמאי", "פיגולן", "פיגול", "לימא", "ליה", "שליחא", "שויתיך", "לתקוני", "ולא", "לעוותי"]

def words : List String := paragraph3 ++ paragraph4
abbrev piggul3210 (heavensAgents : Bool) : Bool := heavensAgents

theorem textualCase  :
    ((words.drop 5).take 5 = ["הכהנים", "שפיגלו", "במקדש", "מזידין", "חייבין"]) ∧
    (piggul3210 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 7 = ["לימא", "ליה", "שליחא", "שויתיך", "לתקוני", "ולא", "לעוותי"]) ∧
    (piggul3210 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsAsAgentsOfHeaven
