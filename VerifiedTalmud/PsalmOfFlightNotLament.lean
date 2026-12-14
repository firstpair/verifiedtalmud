import VerifiedTalmud.Catalog
/-! 7b:11–12. The teaching compares trouble inside one’s house with the war of Gog and Magog and proves it from the psalm of David’s flight from his son Absalom. Only the flight is recorded. Code a psalm as 1 and a lament as 2. The question is that a flight calls for a lament while the verse says a psalm. -/
namespace Talmud.PsalmOfFlightNotLament
open Catalog

def paragraph11 : List String := ["וא\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "קשה", "תרבות", "רעה", "בתוך", "ביתו", "של", "אדם", "יותר", "ממלחמת", "גוג", "ומגוג", "שנאמר", "(תהלים", "ג,", "א)", "מזמור", "לדוד", "בברחו", "מפני", "אבשלום", "בנו", "וכתיב", "בתריה", "(תהלים", "ג,", "ב)", "ה'", "מה", "רבו", "צרי", "רבים", "קמים", "עלי", "ואילו", "גבי", "מלחמת", "גוג", "ומגוג", "כתיב", "(תהלים", "ב,", "א)", "למה", "רגשו", "גוים", "ולאומים", "יהגו", "ריק", "ואילו", "מה", "רבו", "צרי", "לא", "כתיב:"]
def paragraph12 : List String := ["מזמור", "לדוד", "בברחו", "מפני", "אבשלום", "בנו", "מזמור", "לדוד", "קינה", "לדוד", "מיבעי", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev fledFrom (p : Person) : Option Person := if p = «king-david» then some «absalom» else none
abbrev expectedTitle (flight : Bool) := if flight then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «king-david» then decide ((words.drop 23).take 1 = ["לדוד"]) else
  if p = «absalom» then decide ((words.drop 26).take 1 = ["אבשלום"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «king-david» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 7).take 11 = ["קשה", "תרבות", "רעה", "בתוך", "ביתו", "של", "אדם", "יותר", "ממלחמת", "גוג", "ומגוג"]) ∧
    (fledFrom «king-david» = some «absalom») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «king-david» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 67).take 6 = ["מזמור", "לדוד", "קינה", "לדוד", "מיבעי", "ליה"]) ∧
    (expectedTitle true = 2 ∧ expectedTitle true ≠ 1 ∧ fledFrom «absalom» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PsalmOfFlightNotLament
