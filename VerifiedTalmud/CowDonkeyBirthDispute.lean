import VerifiedTalmud.Catalog
/-! 100a:1. Competing timing claims. They divide the offspring. -/
namespace Talmud.CowDonkeyBirthDispute
open Catalog

def words : List String := ["מתני׳", "המחליף", "פרה", "בחמור", "וילדה", "וכן", "המוכר", "שפחתו", "וילדה", "זה", "אומר", "עד", "שלא", "מכרתי", "וזה", "אומר", "משלקחתי", "יחלוקו"]

abbrev divide4436 (sellerClaim buyerClaim : Bool) : Bool := sellerClaim && buyerClaim

theorem textualCase  :
    ((words.drop 1).take 4 = ["המחליף", "פרה", "בחמור", "וילדה"]) ∧
    (divide4436 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 1 = ["יחלוקו"]) ∧
    (divide4436 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowDonkeyBirthDispute
