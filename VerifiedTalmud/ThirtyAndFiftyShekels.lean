import VerifiedTalmud.Catalog
/-! 51a:2–3. Thirty and fifty, as the Mishna lists them. The cases are learned from one another. -/
namespace Talmud.ThirtyAndFiftyShekels
open Catalog

def paragraph2 : List String := ["שלשים", "של", "עבד", "חמשים", "של", "אונס", "ושל", "מפתה", "וכו':", "הא", "תו", "למה", "לי", "הא", "תנא", "ליה", "רישא"]
def paragraph3 : List String := ["אונס", "ומוציא", "שם", "רע", "איצטריך", "סלקא", "דעתך", "אמינא", "כיון", "דלא", "כתיב", "בהו", "שקלים", "אימא", "זוזי", "בעלמא", "קמ\"ל", "דמילף", "קא", "ילפי", "מהדדי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev inShekels (shekelWritten learnedFromEachOther : Bool) := shekelWritten || learnedFromEachOther

theorem textualCase (slave seducer : Nat) :
    ((words.drop 0).take 8 = ["שלשים", "של", "עבד", "חמשים", "של", "אונס", "ושל", "מפתה"]) ∧
    (slave = 30 → seducer = 50 → seducer - slave = 20) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    ((words.drop 25).take 8 = ["כיון", "דלא", "כתיב", "בהו", "שקלים", "אימא", "זוזי", "בעלמא"]) ∧
    (inShekels false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThirtyAndFiftyShekels
