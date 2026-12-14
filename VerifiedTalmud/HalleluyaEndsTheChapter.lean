import VerifiedTalmud.Catalog
/-! 117b:1–2. One would hold that halleluya opens the next chapter and the other that it closes the chapter before. All hold that halleluya ends the chapter, and “until” in the shorter wording includes its end point. -/
namespace Talmud.HalleluyaEndsTheChapter
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "למ\"ד", "עד", "אם", "הבנים", "שמחה", "סבר", "הללויה", "ריש", "פירקא", "ומאן", "דאמר", "עד", "בצאת", "ישראל", "סבר", "הללויה", "סוף", "פירקא"]
def paragraph2 : List String := ["רב", "חסדא", "מתרץ", "לטעמיה", "דכולי", "עלמא", "סברי", "הללויה", "סוף", "פירקא", "מ\"ד", "עד", "בצאת", "ישראל", "שפיר", "ומאן", "דאמר", "עד", "אם", "הבנים", "שמחה", "עד", "ועד", "בכלל"]

def words : List String := paragraph1 ++ paragraph2
abbrev differ (firstSaysItOpens secondSaysItOpens : Bool) := firstSaysItOpens != secondSaysItOpens
abbrev sameExtent (halleluyaEndsChapter untilIsInclusive : Bool) := halleluyaEndsChapter && untilIsInclusive

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 22).take 4 = ["רב", "חסדא", "מתרץ", "לטעמיה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 3 = ["הללויה", "ריש", "פירקא"]) ∧
    (differ a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (e i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 26).take 6 = ["דכולי", "עלמא", "סברי", "הללויה", "סוף", "פירקא"]) ∧
    (sameExtent e i = true ↔ e = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.HalleluyaEndsTheChapter
