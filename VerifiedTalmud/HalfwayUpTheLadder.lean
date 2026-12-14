import VerifiedTalmud.Catalog
/-! 81a:12–13. Count the rungs of the ladder and take the midpoint as the place he reached. The man is Rav Amram the Pious of the preceding lines. Measure the crossing in equal units and take the midpoint as the place he reached. -/
namespace Talmud.HalfwayUpTheLadder
open Catalog

def paragraph12 : List String := ["כי", "מטא", "לפלגא", "דרגא", "איפשח", "רמא", "קלא", "נורא", "בי", "עמרם", "אתו", "רבנן", "אמרו", "ליה", "כסיפתינן", "אמר", "להו", "מוטב", "תיכספו", "בי", "עמרם", "בעלמא", "הדין", "ולא", "תיכספו", "מיניה", "לעלמא", "דאתי", "אשבעיה", "דינפק", "מיניה", "נפק", "מיניה", "כי", "עמודא", "דנורא", "אמר", "ליה", "חזי", "דאת", "נורא", "ואנא", "בישרא", "ואנא", "עדיפנא", "מינך"]
def paragraph13 : List String := ["רבי", "מאיר", "הוה", "מתלוצץ", "בעוברי", "עבירה", "יומא", "חד", "אידמי", "ליה", "שטן", "כאיתתא", "בהך", "גיסא", "דנהרא", "לא", "הוה", "מברא", "נקט", "מצרא", "וקא", "עבר", "כי", "מטא", "פלגא", "מצרא", "שבקיה", "אמר", "אי", "לאו", "דקא", "מכרזי", "ברקיעא", "הזהרו", "בר'", "מאיר", "ותורתו", "שויתיה", "לדמך", "תרתי", "מעי"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav-amram-the-pious» then decide ((words.drop 9).take 1 = ["עמרם"]) else
  if p = «rabbi-meir» then decide ((words.drop 46).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (half total : Nat) :
    (inPassage «rav-amram-the-pious» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["כי", "מטא", "לפלגא", "דרגא"]) ∧
    (2*half = total → total - half = half) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (half total : Nat) :
    (inPassage «rav-amram-the-pious» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 68).take 4 = ["כי", "מטא", "פלגא", "מצרא"]) ∧
    (2*half = total → total - half = half) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfwayUpTheLadder
