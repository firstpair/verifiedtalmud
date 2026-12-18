import VerifiedTalmud.Catalog
/-! 14a:6–7. The flag says whether it was brought onto the altar. Not found. -/
namespace Talmud.PiggulBecomesNotar
open Catalog

def paragraph6 : List String := ["אלמה", "לא", "משכחת", "לה", "כגון", "שהעלה", "אבר", "פיגול", "לגבי", "מזבח", "דפקע", "פיגוליה", "מיניה", "והוה", "ליה", "נותר"]
def paragraph7 : List String := ["וכדאמר", "עולא", "קומץ", "פיגול", "שהעלה", "לגבי", "מזבח", "פקע", "פיגולו", "ממנו", "והוה", "ליה", "נותר", "באבר", "אחד", "קא", "מיירי", "בשני", "אברים", "לא", "קמיירי", "ונותר", "ופיגול", "בחד", "אבר", "לא", "משכחת", "לה"]

def words : List String := paragraph6 ++ paragraph7
abbrev notar3184 (onAltar : Bool) : Bool := onAltar

theorem textualCase  :
    ((words.drop 4).take 12 = ["כגון", "שהעלה", "אבר", "פיגול", "לגבי", "מזבח", "דפקע", "פיגוליה", "מיניה", "והוה", "ליה", "נותר"]) ∧
    (notar3184 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 7 = ["ונותר", "ופיגול", "בחד", "אבר", "לא", "משכחת", "לה"]) ∧
    (notar3184 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulBecomesNotar
