import VerifiedTalmud.Catalog
/-! 142a:16–17. The first flag records that the view was stated to be strict, the second that it is now applied to permit. Two measures need two hundred to be neutralized, but each taken alone is neutralized in the hundred. -/
namespace Talmud.SecondMeasureFellIn
open Catalog

def paragraph16 : List String := ["אימר", "דשמעת", "ליה", "לחומרא", "לקולא", "מי", "שמעת", "ליה"]
def paragraph17 : List String := ["אלא", "הוא", "דאמר", "כר\"ש", "כדתנן", "סאה", "תרומה", "שנפלה", "למאה", "ולא", "הספיק", "להגביה", "עד", "שנפלה", "אחרת", "הרי", "זו", "אסורה", "ור\"ש", "מתיר"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayRely (heardStringent appliedLeniently : Bool) := heardStringent && !appliedLeniently

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 2 = ["ור\"ש", "מתיר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["אימר", "דשמעת", "ליה", "לחומרא", "לקולא", "מי", "שמעת", "ליה"]) ∧
    (mayRely true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 4 = ["סאה", "תרומה", "שנפלה", "למאה"]) ∧
    (c = 100 → c < 2 * 100 ∧ 1 * 100 ≤ c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecondMeasureFellIn
