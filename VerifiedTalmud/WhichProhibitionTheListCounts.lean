import VerifiedTalmud.Catalog
/-! 80b:8–11. Record the parent-offspring rule and the separately reported outside violation. For the first animal only the latter explains the entry. The rule concerns reporting, leaving underlying liability for other violations separate. -/
namespace Talmud.WhichProhibitionTheListCounts
open Catalog

def paragraph8 : List String := ["כי", "קא", "חשיב", "לאוי", "דאותו", "ואת", "בנו", "לאוי", "נוכראי", "לא", "קא", "חשיב"]
def paragraph9 : List String := ["ולא", "והא", "קדשים", "בחוץ", "דלאוי", "נוכראי", "נינהו", "וקא", "חשיב", "דקתני", "קדשים", "בחוץ", "הראשון", "חייב", "כרת", "ושניהם", "סופגין", "את", "הארבעים"]
def paragraph10 : List String := ["בשלמא", "שני", "משום", "לאו", "דאותו", "ואת", "בנו", "אלא", "ראשון", "אמאי", "סופג", "לאו", "משום", "לאו", "דשחוטי", "חוץ"]
def paragraph11 : List String := ["כל", "היכא", "דליכא", "לאו", "דאותו", "ואת", "בנו", "חשיב", "לאוי", "נוכראי", "וכל", "היכא", "דאיכא", "לאו", "דאותו", "ואת", "בנו", "לא", "חשיב", "לאוי", "נוכראי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev listed (pairRule outside : Bool) := (pairRule, !pairRule && outside)

theorem textualCase  :
    ((words.drop 22).take 9 = ["קדשים", "בחוץ", "הראשון", "חייב", "כרת", "ושניהם", "סופגין", "את", "הארבעים"] ∧
     (words.drop 38).take 4 = ["אלא", "ראשון", "אמאי", "סופג"]) ∧
    (listed false true = (false,true) ∧ listed false false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 47).take 10 = ["כל", "היכא", "דליכא", "לאו", "דאותו", "ואת", "בנו", "חשיב", "לאוי", "נוכראי"] ∧
     (words.drop 64).take 4 = ["לא", "חשיב", "לאוי", "נוכראי"]) ∧
    ((listed p true = listed p false) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhichProhibitionTheListCounts
