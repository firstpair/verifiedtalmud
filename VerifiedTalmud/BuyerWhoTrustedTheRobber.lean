import VerifiedTalmud.Catalog
/-! 16a:13–14. The first flag says the seller owned the field when he sold it, the second that the buyer trusted him. Without either, the deed is a mere shard and conveys nothing. If the buyer trusted the robber and said nothing, that benefit leads the robber to acquire the field and transfer it to him. -/
namespace Talmud.BuyerWhoTrustedTheRobber
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רמי", "בר", "חמא", "מכדי", "האי", "לוקח", "במאי", "קני", "להאי", "ארעא", "בהאי", "שטרא", "האי", "שטרא", "חספא", "בעלמא", "הוא"]
def paragraph14 : List String := ["א\"ל", "רבא", "תהא", "במאמינו", "בההוא", "הנאה", "דלא", "קאמר", "ליה", "מידי", "וקא", "סמיך", "עליה", "טרח", "ומייתי", "ליה", "גמר", "ומקני", "ליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev buyerAcquires (ownedAtSale relied : Bool) := ownedAtSale || relied

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 5 = ["מתקיף", "לה", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 19).take 3 = ["א\"ל", "רבא", "תהא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["האי", "שטרא", "חספא", "בעלמא", "הוא"]) ∧
    (buyerAcquires o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["בההוא", "הנאה", "דלא", "קאמר", "ליה", "מידי"]) ∧
    (buyerAcquires false true = true ∧ (buyerAcquires o r = false ↔ o = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.BuyerWhoTrustedTheRobber
