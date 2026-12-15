import VerifiedTalmud.Catalog
/-! 26b:4. The flag says the man dozed while travelling; Abaye did. The flag says the verse was read over the sleeper; Rav Yosef read it. -/
namespace Talmud.HowLongWillYouSleepSluggard
open Catalog

def words : List String := ["אביי", "הוה", "ניים", "כדמעייל", "מפומבדיתא", "לבי", "כובי", "קרי", "עליה", "רב", "יוסף", "(משלי", "ו,", "ט)", "עד", "מתי", "עצל", "תשכב", "מתי", "תקום", "משנתך"]

abbrev rebuked (p : Person) (dozing : Bool) : Bool := decide (p = «abaye») && dozing
abbrev rebuker (p : Person) (reads : Bool) : Bool := decide (p = «rav-yosef-b-chiyya») && reads

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["אביי", "הוה", "ניים"]) ∧
    (rebuked «abaye» b = b ∧ rebuked «rav-yosef-b-chiyya» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 4 = ["קרי", "עליה", "רב", "יוסף"]) ∧
    (rebuker «rav-yosef-b-chiyya» b = b ∧ rebuker «abaye» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HowLongWillYouSleepSluggard
