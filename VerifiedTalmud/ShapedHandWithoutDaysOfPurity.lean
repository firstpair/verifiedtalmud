import VerifiedTalmud.Catalog
/-! 28a:5–6. The first flag marks a shaped limb, the second a concern that it came from a sealed body. The baraita has no such concern, so she is impure as after childbirth. The first flag marks a birth known to be now, the second that the birth may have been earlier. Since the rest of the fetus may have come out earlier, she is not given the days of purity. -/
namespace Talmud.ShapedHandWithoutDaysOfPurity
open Catalog

def paragraph5 : List String := ["ת\"ר", "המפלת", "יד", "חתוכה", "ורגל", "חתוכה", "אמו", "טמאה", "לידה", "ואין", "חוששין", "שמא", "מגוף", "אטום", "באו"]
def paragraph6 : List String := ["רב", "חסדא", "ורבה", "בר", "רב", "הונא", "דאמרי", "תרוייהו", "אין", "נותנין", "לה", "ימי", "טוהר", "מ\"ט", "אימא", "הרחיקה", "לידתה"]

def words : List String := paragraph5 ++ paragraph6
abbrev impureForBirth (shapedLimb sealedBodyWorry : Bool) : Bool := shapedLimb && !sealedBodyWorry
abbrev purityDays (birthNow earlierBirthPossible : Bool) : Bool := birthNow && !earlierBirthPossible

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 15).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 17).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 9 = ["אמו", "טמאה", "לידה", "ואין", "חוששין", "שמא", "מגוף", "אטום", "באו"]) ∧
    (impureForBirth true false = true ∧ impureForBirth false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 23).take 5 = ["אין", "נותנין", "לה", "ימי", "טוהר"]) ∧
    (purityDays b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ShapedHandWithoutDaysOfPurity
