import VerifiedTalmud.Catalog
/-! 28b:20–22. The rule is seven years, learned from the second bull of seven years in the Gideon narrative. Rabbi Abba bar Kahana counts eight; the passage names slaughter outside, at night and by a non-priest. -/
namespace Talmud.BullSetAsideSevenYears
open Catalog

def paragraph20 : List String := ["איזהו", "מוקצה", "לעבודת", "כוכבים", "וכו'", "אמר", "ר\"ל", "אין", "אסור", "אלא", "מוקצה", "לשבע", "שנים"]
def paragraph21 : List String := ["שנאמר", "(שופטים", "ו,", "כה)", "ויהי", "בלילה", "ההוא", "ויאמר", "[לו", "ה']", "קח", "את", "פר", "השור", "אשר", "לאביך", "ופר", "השני", "שבע", "שנים"]
def paragraph22 : List String := ["והתם", "מוקצה", "בלחוד", "הוה", "נעבד", "נמי", "הוה", "א\"ר", "אחא", "בר", "יעקב", "מוקצה", "לעבוד", "ולא", "עבדוהו", "רבא", "אמר", "לעולם", "עבדוהו", "וחידוש", "הוא", "כדר'", "אבא", "בר", "כהנא", "דאמר", "רבי", "אבא", "בר", "כהנא", "שמנה", "דברים", "התירו", "באותו", "לילה", "חוץ", "ולילה", "וזרות"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev prohibitedSetAside (years : Nat) : Bool := decide (7 ≤ years)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 41).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rava» then decide ((words.drop 48).take 2 = ["רבא", "אמר"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 58).take 5 = ["דאמר", "רבי", "אבא", "בר", "כהנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 7).take 6 = ["אין", "אסור", "אלא", "מוקצה", "לשבע", "שנים"]) ∧
    (prohibitedSetAside 7 = true ∧ prohibitedSetAside 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (total named : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 63).take 8 = ["שמנה", "דברים", "התירו", "באותו", "לילה", "חוץ", "ולילה", "וזרות"]) ∧
    (total = 8 → named = 3 → total - named = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BullSetAsideSevenYears
