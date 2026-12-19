import VerifiedTalmud.Catalog
/-! 6a:15–19. Nothing. Asked. -/
namespace Talmud.ClingingIsNothing
open Catalog

def paragraph15 : List String := ["ואיבעית", "אימא", "כדקתני", "דאתו", "לקמן", "כי", "תפיס", "לה", "חד", "מינייהו", "ואידך", "מסרך", "בה", "סרוכי", "ואפילו", "לסומכוס", "דאמר", "ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה", "מודה", "סומכוס", "דסרכא", "לאו", "כלום", "היא"]
def paragraph16 : List String := ["אם", "תמצי", "לומר", "תקפה", "אחד", "בפנינו", "מוציאין", "אותה", "מידו", "הקדישה", "אינה", "מקודשת", "אם", "תמצי", "לומר", "תקפה", "אחד", "בפנינו", "אין", "מוציאין", "אותה", "מידו", "הקדישה", "בלא", "תקפה", "מהו"]
def paragraph17 : List String := ["כיון", "דאמר", "מר", "אמירתו", "לגבוה", "כמסירתו", "להדיוט", "דמי", "כמאן", "דתקפה", "דמי"]
def paragraph18 : List String := ["או", "דלמא", "השתא", "מיהא", "הא", "לא", "תקפה", "וכתיב", "(ויקרא", "כז,", "יד)", "ואיש", "כי", "יקדיש", "את", "ביתו", "קדש", "וגו'", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו", "לאפוקי", "האי", "דלא", "ברשותו"]
def paragraph19 : List String := ["ת\"ש", "דההיא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev clinging5531 : Bool := false

theorem textualCase  :
    ((words.drop 23).take 6 = ["מודה", "סומכוס", "דסרכא", "לאו", "כלום", "היא"]) ∧
    (clinging5531 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 4 = ["הקדישה", "בלא", "תקפה", "מהו"]) ∧
    (clinging5531 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClingingIsNothing
