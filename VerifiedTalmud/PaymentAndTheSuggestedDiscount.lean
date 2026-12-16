import VerifiedTalmud.Catalog
/-! 8b:13–14. Use the first account’s fair-value premise. With a positive price, full payment eliminates the concession while no payment leaves the full value. Positive payment can still leave a discount. The continuation on 9a addresses the proposed motive separately. -/
namespace Talmud.PaymentAndTheSuggestedDiscount
open Catalog

def paragraph13 : List String := ["א\"ל", "התם", "מוכחא", "מילתא", "הכא", "מזבן", "קא", "זבנינן"]
def paragraph14 : List String := ["לשון", "אחר", "אמרו", "ליה", "הכא", "לא", "יהיב", "דמי", "הכא", "קא", "יהיב", "דמי", "מאי", "אמרת", "מוזיל", "כהן", "גביה", "דסבר", "כהן", "דכי", "הוי", "ליה", "בכור", "אחרינא", "יהיב", "ניהלי", "לא", "דמסיק", "אדעתיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev concession305 (value paid : Nat) := value - paid

theorem textualCase (v : Nat) :
    ((words.drop 4).take 4 = ["הכא", "מזבן", "קא", "זבנינן"] ∧
     (words.drop 12).take 8 = ["הכא", "לא", "יהיב", "דמי", "הכא", "קא", "יהיב", "דמי"]) ∧
    (v > 0 → concession305 v v = 0 ∧ concession305 v 0 = v ∧ concession305 v 0 > 0) := by
  refine ⟨by decide, ?_⟩
  unfold concession305
  omega

theorem consequence (p v : Nat) :
    ((words.drop 20).take 5 = ["מאי", "אמרת", "מוזיל", "כהן", "גביה"]) ∧
    (p > 0 → (0 < concession305 v p ↔ p < v)) := by
  refine ⟨by decide, ?_⟩
  unfold concession305
  omega

end Talmud.PaymentAndTheSuggestedDiscount
