import VerifiedTalmud.Catalog
/-! 45b:4–7. The first flag says the item is a coin, the second that the opinion allows coins. One’s mind is on the coin’s image, which may be cancelled; on that view only a non-coin effects exchange. The number is gold dinars; the baraita’s rate is twenty-five silver dinars to one gold dinar. -/
namespace Talmud.CoinAsAnInstrumentOfExchange
open Catalog

def paragraph4 : List String := ["איתמר", "רב", "ולוי", "חד", "אמר", "מטבע", "נעשה", "חליפין", "וחד", "אמר", "אין", "מטבע", "נעשה", "חליפין", "אמר", "רב", "פפא", "מ\"ט", "דמ\"ד", "אין", "מטבע", "נעשה", "חליפין", "משום", "דדעתיה", "אצורתא", "וצורתא", "עבידא", "דבטלא"]
def paragraph5 : List String := ["תנן", "הזהב", "קונה", "את", "הכסף", "מאי", "לאו", "בחליפין", "וש\"מ", "מטבע", "נעשה", "חליפין", "לא", "בדמים", "אי", "הכי", "הזהב", "קונה", "[את]", "הכסף", "מחייב", "מבעי", "ליה", "תני", "הזהב", "מחייב"]
def paragraph6 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "הכסף", "אינו", "קונה", "את", "הזהב", "אי", "אמרת", "בשלמא", "בדמים", "היינו", "דאמרינן", "דהבא", "פירא", "וכספא", "טבעא", "וטבעא", "פירא", "לא", "קני", "אלא", "אי", "אמרת", "בחליפין", "תרוייהו", "לקנו", "אהדדי"]
def paragraph7 : List String := ["ועוד", "תניא", "הכסף", "אינו", "קונה", "את", "הזהב", "כיצד", "מכר", "לו", "עשרים", "וחמשה", "דינר", "של", "כסף", "בדינר", "של", "זהב", "אע\"פ", "שמשך", "את", "הכסף", "לא", "קנה", "עד", "שימשוך", "את", "הזהב", "אי", "אמרת", "בשלמא", "בדמים", "משום", "הכי", "לא", "קני", "אלא", "אי", "אמרת", "בחליפין", "נקני"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev exchangeWorks (itemIsCoin coinAllowed : Bool) := !itemIsCoin || coinAllowed
abbrev silverFor (goldDinars : Nat) : Nat := 25 * goldDinars

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["איתמר", "רב", "ולוי"]) else
  if p = «levi-b-sisi» then decide ((words.drop 1).take 3 = ["רב", "ולוי", "חד"]) else
  if p = «rav-pappa» then decide ((words.drop 14).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 23).take 6 = ["משום", "דדעתיה", "אצורתא", "וצורתא", "עבידא", "דבטלא"]) ∧
    (exchangeWorks true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Nat) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 96).take 8 = ["עשרים", "וחמשה", "דינר", "של", "כסף", "בדינר", "של", "זהב"]) ∧
    (g = 1 → silverFor g = 25) := by
  refine ⟨by decide, ?_⟩
  unfold silverFor
  omega

end Talmud.CoinAsAnInstrumentOfExchange
