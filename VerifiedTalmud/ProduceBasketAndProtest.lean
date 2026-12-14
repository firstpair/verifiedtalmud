import VerifiedTalmud.Catalog
/-! 35b:4–5. Rabbi Abba says that if the seller himself carried a basket of produce for the possessor, possession is immediate; otherwise three years are needed. The flag is the seller carrying the basket; years count use. Rav Zevid believes a claim that the possessor was let in only for the produce within three years but not after; Rav Ashi, answering Rav Kahana, says the owner should have protested. Plain Rav Kahana is left unnamed. The flag is a protest. -/
namespace Talmud.ProduceBasketAndProtest
open Catalog

def paragraph4 : List String := ["חזקתן", "שלש", "שנים", "מיום", "ליום", "וכו':", "א\"ר", "אבא", "אי", "דלי", "ליה", "איהו", "גופיה", "צנא", "דפירי", "לאלתר", "הוי", "חזקה", "אמר", "רב", "זביד", "ואם", "טען", "ואמר", "לפירות", "הורדתיו", "נאמן", "והני", "מילי", "בתוך", "שלש", "אבל", "לאחר", "שלש", "לא"]
def paragraph5 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "אי", "לפירא", "אחתיה", "מאי", "הוה", "ליה", "למעבד", "א\"ל", "איבעי", "ליה", "למחויי"]

def words : List String := paragraph4 ++ paragraph5
abbrev presumption (years : Nat) (sellerCarried : Bool) : Bool := sellerCarried || 3 ≤ years
abbrev believedForProduce (years : Nat) (protested : Bool) : Bool := years < 3 || protested

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 6).take 2 = ["א\"ר", "אבא"]) else
  if p = «rav-zevid» then decide ((words.drop 18).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 3 = ["א\"ל", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 10 = ["אי", "דלי", "ליה", "איהו", "גופיה", "צנא", "דפירי", "לאלתר", "הוי", "חזקה"]) ∧
    (presumption 0 true = true ∧ presumption 3 s = true ∧ presumption 2 false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 3 = ["איבעי", "ליה", "למחויי"]) ∧
    (believedForProduce 3 p = p ∧ believedForProduce 2 p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProduceBasketAndProtest
