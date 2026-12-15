import VerifiedTalmud.Catalog
/-! 81a:9–11. The first flag says the accident happened on the way out, the second that the holder could still have sold the item when it happened. Rabba (Rabbah bar Naḥmani) cites the baraita: liable on the way out, exempt on the way back, since he is then like a paid bailee. Rav Naḥman answers that this man’s way back is a way out: had he found a buyer on his return he would have sold the donkey, so the second flag holds and he is liable. -/
namespace Talmud.DonkeyInjuredOnTheWayBack
open Catalog

def paragraph9 : List String := ["ההוא", "גברא", "דזבין", "ליה", "חמרא", "לחבריה", "א\"ל", "קא", "ממטינא", "ליה", "לדוכתא", "פלוני", "אי", "מזדבנא", "מוטב", "ואי", "לא", "מהדרנא", "ליה", "נהליך", "אזל", "ולא", "אזדבנא", "ובהדי", "דקא", "אתא", "אתניס", "אתא", "לקמיה", "דרב", "נחמן", "חייביה"]
def paragraph10 : List String := ["איתיביה", "רבה", "לרב", "נחמן", "נאנסו", "בהליכה", "חייב", "ובחזרה", "פטור", "מפני", "שהוא", "כנושא", "שכר"]
def paragraph11 : List String := ["א\"ל", "חזרה", "דהאי", "הליכה", "היא", "מאי", "טעמא", "סברא", "הוא", "בחזירתו", "אילו", "אשכח", "לזבוניה", "מי", "לא", "זבנה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev liable (outbound couldStillSell : Bool) : Bool := outbound || couldStillSell

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 28).take 3 = ["לקמיה", "דרב", "נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 32).take 4 = ["איתיביה", "רבה", "לרב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 36).take 5 = ["נאנסו", "בהליכה", "חייב", "ובחזרה", "פטור"]) ∧
    (liable true s = true ∧ liable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 54).take 7 = ["בחזירתו", "אילו", "אשכח", "לזבוניה", "מי", "לא", "זבנה"]) ∧
    (liable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyInjuredOnTheWayBack
