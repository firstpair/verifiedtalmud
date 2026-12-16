import VerifiedTalmud.Catalog
/-! 72b:18–19. The baraita raises this possibility. The verse continued on 73a requires a different time, so the initial days fail the timing test. The suggested one-day reading is challenged. During the initial period neither one day nor a longer run within that period passes this test for three-day ziva. -/
namespace Talmud.ThreeDaysAtTheBeginningOfNidda
open Catalog

def paragraph18 : List String := ["הני", "הלכות", "נינהו", "הני", "קראי", "נינהו", "דתניא", "יכול", "הרואה", "ג'", "ימים", "בתחילת", "נדה", "רצופים", "תהא", "זבה"]
def paragraph19 : List String := ["ומה", "אני", "מקיים", "(ויקרא", "טו,", "יט)", "אשה", "כי", "תהיה", "זבה", "דם", "יהיה", "זובה", "ברואה", "יום", "אחד", "(אבל", "הרואה", "ג'", "ימים", "בתחילה", "תהיה", "זבה)", "תלמוד", "לומר"]

def words : List String := paragraph18 ++ paragraph19
abbrev candidate263 (outsidePeriod : Bool) (days : Nat) := outsidePeriod = true ∧ 3 ≤ days

theorem textualCase  :
    ((words.drop 7).take 9 = ["יכול", "הרואה", "ג'", "ימים", "בתחילת", "נדה", "רצופים", "תהא", "זבה"]) ∧
    (¬ candidate263 false 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 16).take 3 = ["ומה", "אני", "מקיים"] ∧
     (words.drop 29).take 3 = ["ברואה", "יום", "אחד"] ∧
     (words.drop 39).take 2 = ["תלמוד", "לומר"]) ∧
    (¬ candidate263 false n) := by
  refine ⟨by decide, ?_⟩
  simp [candidate263]

end Talmud.ThreeDaysAtTheBeginningOfNidda
