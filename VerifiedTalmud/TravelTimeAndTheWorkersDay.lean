import VerifiedTalmud.Catalog
/-! 83b:1–2. On the stated schedule departure for the field counts toward paid time. Return to the city is at the worker’s own expense. Apply the schedule only in the proposed settings without a common custom or under the stated express term. Equality requires no homeward travel time. -/
namespace Talmud.TravelTimeAndTheWorkersDay
open Catalog

def paragraph1 : List String := ["פועל", "בכניסתו", "משלו", "ביציאתו", "משל", "בעל", "הבית", "שנאמר", "(תהלים", "קד,", "כב)", "תזרח", "השמש", "יאספון", "ואל", "מעונתם", "ירבצון", "יצא", "אדם", "לפעלו", "ולעבודתו", "עדי", "ערב"]
def paragraph2 : List String := ["וליחזי", "היכי", "נהיגי", "בעיר", "חדשה", "וניחזי", "מהיכא", "קא", "אתו", "בנקוטאי", "איבעית", "אימא", "דאמר", "להו", "דאגריתו", "לי", "כפועל", "דאורייתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev paid76 (outbound work : Nat) := outbound + work
abbrev elapsed76 (outbound work homeward : Nat) := outbound + work + homeward

theorem textualCase (o w h : Nat) :
    ((words.drop 0).take 7 = ["פועל", "בכניסתו", "משלו", "ביציאתו", "משל", "בעל", "הבית"] ∧
     (words.drop 17).take 6 = ["יצא", "אדם", "לפעלו", "ולעבודתו", "עדי", "ערב"]) ∧
    (elapsed76 o w h - paid76 o w = h) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed76 paid76
  omega

theorem consequence (o w h : Nat) :
    ((words.drop 23).take 5 = ["וליחזי", "היכי", "נהיגי", "בעיר", "חדשה"] ∧
     (words.drop 32).take 1 = ["בנקוטאי"] ∧
     (words.drop 37).take 4 = ["דאגריתו", "לי", "כפועל", "דאורייתא"]) ∧
    (paid76 o w = elapsed76 o w h ↔ h = 0) := by
  refine ⟨by decide, ?_⟩
  unfold paid76 elapsed76
  omega

end Talmud.TravelTimeAndTheWorkersDay
