import VerifiedTalmud.Catalog
/-! 19b:5–6. Rava answers from the plural “shall fall.” Without it one day might be enough. With it at least two days must have passed. -/
namespace Talmud.DaysThatFall
open Catalog

def paragraph5 : List String := ["א\"ל", "רב", "פפא", "לאביי", "הלין", "ימים", "דקאמרינן", "דנפק", "חד", "ומתחילין", "תרין", "או", "דלמא", "דנפקין", "תרין", "ומתחילין", "תלתא", "לא", "הוה", "בידיה", "אתא", "שייליה", "לרבא", "א\"ל", "יפלו", "כתיב"]
def paragraph6 : List String := ["ואיצטריך", "למיכתב", "ימים", "ואיצטריך", "למיכתב", "יפלו", "דאי", "כתב", "רחמנא", "ימים", "ולא", "כתב", "יפלו", "ה\"א", "עד", "דנפקין", "תרין", "ועיילין", "תלתא", "כתב", "רחמנא", "יפלו", "ואי", "כתב", "יפלו", "ולא", "כתב", "ימים", "הוה", "אמינא", "אפילו", "חד", "כתב", "רחמנא", "ימים:"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["שייליה", "לרבא"]) else
  false

theorem textualCase (passed begin : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["דנפקין", "תרין", "ומתחילין", "תלתא"]) ∧
    (passed = 2 → begin = passed + 1 → begin = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (days passed : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 4 = ["הוה", "אמינא", "אפילו", "חד"]) ∧
    (2 ≤ days → passed = days → 1 < passed) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DaysThatFall
