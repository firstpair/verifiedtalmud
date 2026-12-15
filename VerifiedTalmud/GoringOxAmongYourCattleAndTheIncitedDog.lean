import VerifiedTalmud.Catalog
/-! 24b:5–6. They tell the owner: you have a goring ox in your herd, guard the whole herd; the flags mark the warning to the owner and a goring ox in the herd. Since he knew his dog could be incited, he should not have kept it; the inciter himself is surely exempt, and the dilemma stays open here. The flags mark that knowledge and keeping the dog. -/
namespace Talmud.GoringOxAmongYourCattleAndTheIncitedDog
open Catalog

def paragraph5 : List String := ["אלא", "היכי", "מייעדי", "ליה", "דאמרי", "תורא", "נגחנא", "אית", "לך", "בבקרך", "אבעי", "לך", "לנטורי", "לכוליה", "בקרא"]
def paragraph6 : List String := ["אבעיא", "להו", "המשסה", "כלבו", "של", "חבירו", "בחבירו", "מהו", "משסה", "ודאי", "פטור", "בעל", "כלב", "מאי", "מי", "אמרינן", "מצי", "א\"ל", "אנא", "מאי", "עבידנא", "ליה", "או", "דלמא", "אמרינן", "ליה", "כיון", "דידעת", "בכלבך", "דמשסי", "ליה", "ומשתסי", "לא", "אבעי", "לך", "לאשהוייה"]

def words : List String := paragraph5 ++ paragraph6
abbrev forewarned (toldOwner goringOxAmongHerd : Bool) : Bool := toldOwner && goringOxAmongHerd
abbrev ownerLiable (knewDogIncitable keptIt : Bool) : Bool := knewDogIncitable && keptIt

theorem textualCase (t : Bool) :
    ((words.drop 5).take 5 = ["תורא", "נגחנא", "אית", "לך", "בבקרך"]) ∧
    (forewarned true true = true ∧ forewarned t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (k : Bool) :
    ((words.drop 41).take 6 = ["כיון", "דידעת", "בכלבך", "דמשסי", "ליה", "ומשתסי"]) ∧
    (ownerLiable true true = true ∧ ownerLiable false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GoringOxAmongYourCattleAndTheIncitedDog
