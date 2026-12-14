import VerifiedTalmud.Catalog
/-! 46a:3–4. The flag marks coined money. Twelve thousands, which he transferred along with the threshold of his house. -/
namespace Talmud.CoinNotAcquiredByExchange
open Catalog

def paragraph3 : List String := ["והא", "עומד", "בגורן", "קתני", "בגורן", "שאינו", "שלו", "ואיכפל", "תנא", "לאשמועינן", "גברא", "ערטילאי", "דלית", "ליה", "ולא", "כלום", "אלא", "לאו", "שמע", "מינה", "אין", "מטבע", "נקנה", "בחליפין", "שמע", "מינה"]
def paragraph4 : List String := ["ואף", "רב", "פפא", "הדר", "ביה", "כי", "הא", "דרב", "פפא", "הוו", "ליה", "תריסר", "אלפי", "דינרי", "בי", "חוזאי", "אקנינהו", "לרב", "שמואל", "בר", "אחא", "אגב", "אסיפא", "דביתיה", "כי", "אתא", "נפק", "לאפיה", "עד", "תווך"]

def words : List String := paragraph3 ++ paragraph4
abbrev byExchange (coin : Bool) := !coin

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 28).take 1 = ["פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 20).take 4 = ["אין", "מטבע", "נקנה", "בחליפין"]) ∧
    (byExchange c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 37).take 3 = ["תריסר", "אלפי", "דינרי"]) ∧
    (d = 12 * 1000 → d = 12000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CoinNotAcquiredByExchange
