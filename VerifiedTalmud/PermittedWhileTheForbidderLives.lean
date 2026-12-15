import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 54a:18–19. The flag marks that the factor forbidding her still exists (the flow, the brother, the husband); the string names the woman. Rav Aha son of Rav Ika objects that a married woman can become permitted while her husband lives, by divorce, unlike the other two. The inputs are as before. Rav Aha of Difti questions the premise that a menstruating woman and a brother’s wife become permitted once the factor ends; the model records the premise he questions. Ravina is taken to be Ravina I, the catalog’s plain Ravina. -/
namespace Talmud.PermittedWhileTheForbidderLives
open Catalog

def paragraph18 : List String := ["מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "מה", "לנדה", "ואשת", "אח", "שכן", "אין", "להם", "היתר", "בחיי", "אוסרן", "תאמר", "באשת", "איש", "שכן", "יש", "לה", "היתר", "בחיי", "אוסרה"]
def paragraph19 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "אטו", "נדה", "ואשת", "אח", "בחיי", "אוסרן", "הוא", "דאין", "להם", "היתר", "אבל", "לאחר", "מכאן", "יש", "להם", "היתר", "נדה"]

def words : List String := paragraph18 ++ paragraph19
abbrev permittedWhile (forbidderActive : Bool) (woman : String) : Bool := if forbidderActive then decide (woman = "married woman") else true

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 28).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 31).take 1 = ["לרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 9 = ["שכן", "אין", "להם", "היתר", "בחיי", "אוסרן", "תאמר", "באשת", "איש"]) ∧
    (permittedWhile true "married woman" = true ∧ permittedWhile true "niddah" = false ∧ permittedWhile true "brother’s wife" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 32).take 16 = ["אטו", "נדה", "ואשת", "אח", "בחיי", "אוסרן", "הוא", "דאין", "להם", "היתר", "אבל", "לאחר", "מכאן", "יש", "להם", "היתר"]) ∧
    (permittedWhile false "niddah" = true ∧ permittedWhile false "brother’s wife" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedWhileTheForbidderLives
