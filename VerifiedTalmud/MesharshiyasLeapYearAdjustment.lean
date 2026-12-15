import VerifiedTalmud.Catalog
/-! 9a:1–2. Use the passage’s schematic twelve-month year and count the positive excess in whole days. Apply the one-day adjustment in the range from six to twelve full months. -/
namespace Talmud.MesharshiyasLeapYearAdjustment
open Catalog

def paragraph1 : List String := ["קדים", "אתי", "סיהרא", "תלתא", "יומי", "השתא", "נמי", "קא", "קדים", "אתי", "תרי", "יומי"]
def paragraph2 : List String := ["כדאמר", "רב", "משרשיא", "כגון", "שהיתה", "שנה", "מעוברת", "הכא", "נמי", "כגון", "שהיתה", "שנה", "שלפניה", "מעוברת", "ועיבור", "שנה", "חודש", "דל", "ירחא", "מליא", "בהדי", "ירחא", "חסירא", "ואכתי", "חד", "יומא", "לא", "אדעתייהו", "דאינשי"]

def words : List String := paragraph1 ++ paragraph2
abbrev yearDays (full : Nat) := 30 * full + 29 * (12 - full)
abbrev early (full offset : Nat) := yearDays full - 354 - offset

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 13).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 5 = ["קדים", "אתי", "סיהרא", "תלתא", "יומי"] ∧
     (words.drop 7).take 5 = ["קא", "קדים", "אתי", "תרי", "יומי"]) ∧
    (yearDays 6 = 354 ∧ early 8 0 = 2 ∧ early 9 0 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 12).take 3 = ["כדאמר", "רב", "משרשיא"] ∧
     (words.drop 29).take 6 = ["דל", "ירחא", "מליא", "בהדי", "ירחא", "חסירא"] ∧
     (words.drop 35).take 6 = ["ואכתי", "חד", "יומא", "לא", "אדעתייהו", "דאינשי"]) ∧
    (6 ≤ n → n ≤ 12 → (early n 1 ≤ 1 ↔ n ≤ 8)) := by
  refine ⟨by decide, ?_⟩
  unfold early yearDays
  omega

end Talmud.MesharshiyasLeapYearAdjustment
