import VerifiedTalmud.Catalog
/-! 23a:4–7. In Rava’s report of Abaye’s difficulty an independent collapse of a fence ends the initial force. If the owner then failed to repair when able, the property basis can cover exposed loss while leaving the concealed-goods exemption intact. For a personal injury with the other conditions satisfied, count the four additional heads in the discussion only when the direct-force basis applies. The property-only account supplies none of those four. -/
namespace Talmud.WhenTheFireOutlastsItsArrows
open Catalog

def paragraph4 : List String := ["אי", "הכי", "לענין", "גלוי", "נמי", "כלו", "ליה", "חציו"]
def paragraph5 : List String := ["אלא", "למאן", "דאית", "ליה", "משום", "חציו", "אית", "ליה", "נמי", "משום", "ממונו", "וכגון", "שהיה", "לו", "לגודרה", "ולא", "גדרה", "דהתם", "שורו", "הוא", "ולא", "טפח", "באפיה"]
def paragraph6 : List String := ["וכי", "מאחר", "דמאן", "דאית", "ליה", "משום", "חציו", "אית", "ליה", "נמי", "משום", "ממונו", "מאי", "בינייהו"]
def paragraph7 : List String := ["איכא", "בינייהו", "לחייבו", "בארבעה", "דברים:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context23ap2 : List String := ["אמר", "רבא", "קשיא", "ליה", "לאביי", "למ\"ד", "אשו", "משום", "חציו", "טמון", "באש", "דפטר", "רחמנא", "היכי", "משכחת", "לה"]
def context23ap3 : List String := ["וניחא", "ליה", "כגון", "שנפלה", "דליקה", "לאותו", "חצר", "ונפלה", "גדר", "שלא", "מחמת", "דליקה", "והלכה", "והדליקה", "והזיקה", "בחצר", "אחרת", "דהתם", "כלו", "ליה", "חציו"]
def ordinary (direct neglected hidden : Bool) :=
  direct || (neglected && !hidden)
def additions (arrows continuing : Bool) := if arrows && continuing then 4 else 0
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context23ap2.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((context23ap2.drop 4).take 1 = ["לאביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["לענין", "גלוי", "נמי", "כלו", "ליה", "חציו"] ∧
     (words.drop 14).take 5 = ["אית", "ליה", "נמי", "משום", "ממונו"] ∧
     (words.drop 20).take 5 = ["שהיה", "לו", "לגודרה", "ולא", "גדרה"]) ∧
    (((context23ap3.drop 7).take 5 = ["ונפלה", "גדר", "שלא", "מחמת", "דליקה"]) ∧ (ordinary false n false = n ∧ ordinary false n true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (c : Bool) :
    ((words.drop 43).take 2 = ["מאי", "בינייהו"] ∧
     (words.drop 47).take 3 = ["לחייבו", "בארבעה", "דברים:"]) ∧
    (additions true c ≠ additions false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhenTheFireOutlastsItsArrows
