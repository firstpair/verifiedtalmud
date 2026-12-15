import VerifiedTalmud.Catalog
/-! 61a:4–5. Hold the written acknowledgment fixed and test whether removal is still blocked pending payment. In the separate question about observation, assume the gates make visitors’ arrival known. Test the possibility of an unexpected arrival. -/
namespace Talmud.ReceiptAndTravelingPeddlers
open Catalog

def paragraph4 : List String := ["המטהר", "יינו", "של", "עובד", "כוכבים", "ונותנו", "ברשותו", "והלה", "כותב", "לו", "התקבלתי", "ממך", "מעות", "מותר", "אבל", "אם", "ירצה", "ישראל", "להוציא", "ואינו", "מניחו", "עד", "שיתן", "לו", "את", "מעותיו", "זה", "היה", "מעשה", "בבית", "שאן", "ואסרו:"]
def paragraph5 : List String := ["גמ׳", "בעיר", "שכולה", "עובדי", "כוכבים", "נמי", "והאיכא", "רוכלין", "המחזירין", "בעיירות", "אמר", "שמואל", "בעיר", "שיש", "לה", "דלתים", "ובריח"]

def words : List String := paragraph4 ++ paragraph5
abbrev freeAccess (receipt holdsUntilPayment : Bool) := receipt && !holdsUntilPayment
abbrev surprise (peddlers announced : Bool) := peddlers && !announced

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 42).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 7 = ["והלה", "כותב", "לו", "התקבלתי", "ממך", "מעות", "מותר"] ∧
     (words.drop 19).take 7 = ["ואינו", "מניחו", "עד", "שיתן", "לו", "את", "מעותיו"]) ∧
    (freeAccess true h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 4 = ["והאיכא", "רוכלין", "המחזירין", "בעיירות"] ∧
     (words.drop 42).take 7 = ["אמר", "שמואל", "בעיר", "שיש", "לה", "דלתים", "ובריח"]) ∧
    (surprise p true = false ∧ surprise p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ReceiptAndTravelingPeddlers
