import VerifiedTalmud.Catalog
/-! 141a:10. One hundred. “Whoever informs me.” -/
namespace Talmud.WhoeverInformsMe
open Catalog

def words : List String := ["והא", "דתניא", "ילדה", "זכר", "ונקבה", "אין", "לו", "אלא", "מנה", "היכי", "משכחת", "לה", "אמר", "רבינא", "במבשרני"]

abbrev payout3403 : Nat := 100

theorem textualCase  :
    ((words.drop 2).take 7 = ["ילדה", "זכר", "ונקבה", "אין", "לו", "אלא", "מנה"]) ∧
    (payout3403 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 3 = ["אמר", "רבינא", "במבשרני"]) ∧
    (payout3403 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoeverInformsMe
