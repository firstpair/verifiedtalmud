import VerifiedTalmud.Catalog
/-! 20b:3. If successive replies each stay within Abaye’s limit, the second cannot exceed the original challenge in the measure used. Both questions in the example have three words. The reply meets the limit exactly. -/
namespace Talmud.AbayeReplyBound
open Catalog

def words : List String := ["אמר", "אביי", "הלכך", "האי", "צורבא", "מרבנן", "דאמר", "ליה", "חבריה", "מלתא", "לא", "להדר", "ליה", "מלתא", "טפי", "ממאי", "דאמר", "ליה", "חבריה", "דאיהו", "אמר", "ליה", "מה", "זו", "סמיכה", "וקא", "מהדר", "ליה", "מה", "זו", "שתיקה:"]

def measured (reply prompt : Nat) := reply ≤ prompt

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 9 = ["לא", "להדר", "ליה", "מלתא", "טפי", "ממאי", "דאמר", "ליה", "חבריה"]) ∧
    (measured b a → measured c b → measured c a) := by
  refine ⟨by decide, ?_⟩
  unfold measured
  omega

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 3 = ["מה", "זו", "סמיכה"] ∧
     (words.drop 28).take 3 = ["מה", "זו", "שתיקה:"]) ∧
    (measured ["מה","זו","שתיקה"].length ["מה","זו","סמיכה"].length ∧ ¬measured 4 3) := by
  refine ⟨by decide, ?_⟩
  unfold measured
  decide

end Talmud.AbayeReplyBound
