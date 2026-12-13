import VerifiedTalmud.Catalog
/-! 135b:5–6. With distinct days for the two events, the two readings assign different day numbers exactly when birth precedes immersion. The first opinion keeps day eight in either order. Use inclusive day numbering from birth. Swapping the relative order while holding the birth date fixed shifts the calendar target by exactly seven days. -/
namespace Talmud.HamaAndTheOrderOfBirthAndImmersion
open Catalog

def paragraph5 : List String := ["ויש", "יליד", "בית", "שנימול", "לשמנה", "כיצד", "לקח", "שפחה", "ונתעברה", "אצלו", "וילדה", "זהו", "יליד", "בית", "הנימול", "לשמנה", "רב", "חמא", "אומר", "ילדה", "ואח\"כ", "הטבילה", "זהו", "יליד", "בית", "שנימול", "לאחד", "הטבילה", "ואחר", "כך", "ילדה", "זהו", "יליד", "בית", "הנימול", "לשמנה"]
def paragraph6 : List String := ["ותנא", "קמא", "לא", "שני", "ליה", "בין", "הטבילה", "ואח\"כ", "ילדה", "בין", "ילדה", "ואח\"כ", "הטבילה", "דאע\"ג", "דאין", "אמו", "טמאה", "לידה", "נימול", "לשמנה"]

def words : List String := paragraph5 ++ paragraph6
def target (hama : Bool) (birth immersion : Nat) := if hama && decide (birth < immersion) then 1 else 8

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 16).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase (b i : Nat) :
    (inPassage «rav-hama» = true ∧
     (words.drop 19).take 8 = ["ילדה", "ואח\"כ", "הטבילה", "זהו", "יליד", "בית", "שנימול", "לאחד"] ∧
     (words.drop 36).take 5 = ["ותנא", "קמא", "לא", "שני", "ליה"]) ∧
    (b ≠ i → (target true b i ≠ target false b i ↔ b < i)) := by
  refine ⟨by decide, ?_⟩
  simp [target]

theorem consequence (i b j : Nat) :
    (inPassage «rav-hama» = true ∧
     (words.drop 27).take 9 = ["הטבילה", "ואחר", "כך", "ילדה", "זהו", "יליד", "בית", "הנימול", "לשמנה"] ∧
     (words.drop 25).take 2 = ["שנימול", "לאחד"]) ∧
    (i < b → b < j → b+target true b i-1 = b+target true b j-1+7) := by
  refine ⟨by decide, ?_⟩
  intro h k; simp [target,Nat.not_lt.mpr (Nat.le_of_lt h),k]

end Talmud.HamaAndTheOrderOfBirthAndImmersion
