import VerifiedTalmud.Catalog
/-! 8a:6. Mustard. Asked. -/
namespace Talmud.BasketOfMustard
open Catalog

def words : List String := ["גמ׳", "רואין", "את", "הקופה", "כאילו", "מלאה", "חרדל", "ונזיר", "כל", "ימיו", "ואמאי", "וליחזייה", "כאילו", "מלאה", "קישואין", "ודלועין", "ותיהוי", "ליה", "תקנתא"]

abbrev mustard5364 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["רואין", "את", "הקופה", "כאילו", "מלאה", "חרדל"]) ∧
    (mustard5364 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["וליחזייה", "כאילו", "מלאה", "קישואין", "ודלועין"]) ∧
    (mustard5364 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BasketOfMustard
