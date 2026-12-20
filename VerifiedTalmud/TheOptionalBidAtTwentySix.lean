import VerifiedTalmud.Catalog
import VerifiedTalmud.OpeningTheBidding
/-! 27b:3. Apply the earlier five-sela addition only to the initial twenty. Four dinars make one sela. The text expressly supplies the extra dinar here, a detail raised in the discussion with Rava. Use the stated optional price as the threshold for willingness. Below it the competing bid can stand. -/
namespace Talmud.TheOptionalBidAtTwentySix
open Catalog

def words : List String := ["אמר", "אחד", "הרי", "שלי", "בעשרים", "ושש", "אם", "רצו", "הבעלים", "ליתן", "שלשים", "ואחד", "ודינר", "הבעלים", "קודמין", "ואם", "לאו", "אומר", "לו", "הגעתיך:"]
def context27bp14 : List String := ["וליתני", "דינר", "לא", "דק", "ולא", "והא", "קתני", "אם", "רצו", "הבעלים", "ליתן", "שלשים", "ואחד", "ודינר", "בעלים", "קודמין", "אלא", "אמר", "רבא", "דאמור", "בעלים", "פרוטה", "ולא", "דק:"]
def context27bp2 : List String := ["בעשרים", "ושלש", "הבעלים", "נותנין", "עשרים", "ושמונה", "בעשרים", "וארבע", "הבעלים", "נותנין", "עשרים", "ותשע", "בעשרים", "וחמש", "הבעלים", "נותנין", "שלשים", "שאין", "מוסיפין", "חומש", "על", "עלויו", "של", "זה"]


def ordinaryDinars (bid : Nat) := 4 * OpeningTheBidding.payment 20 bid
def precedence (willingDinars : Nat) := decide (ordinaryDinars 26 + 1 ≤ willingDinars)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context27bp14.drop 17).take 2 = ["אמר", "רבא"]) else
  false

theorem extraDinar :
    (inPassage «rava» = true ∧
     (context27bp2.drop 17).take 7 = ["שאין", "מוסיפין", "חומש", "על", "עלויו", "של", "זה"] ∧
     (words.drop 0).take 6 = ["אמר", "אחד", "הרי", "שלי", "בעשרים", "ושש"] ∧
     (words.drop 10).take 3 = ["שלשים", "ואחד", "ודינר"]) ∧
    (ordinaryDinars 26 = 124 ∧ ordinaryDinars 26 + 1 = 31 * 4 + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem decline (n : Nat) :
    ((words.drop 13).take 7 = ["הבעלים", "קודמין", "ואם", "לאו", "אומר", "לו", "הגעתיך:"]) ∧
    ((precedence n = true ↔ 125 ≤ n) ∧ precedence 124 = false) := by
  refine ⟨by decide, ?_⟩
  constructor
  · change decide (125 ≤ n) = true ↔ 125 ≤ n
    exact ⟨of_decide_eq_true, fun h => decide_eq_true h⟩
  · decide

end Talmud.TheOptionalBidAtTwentySix
