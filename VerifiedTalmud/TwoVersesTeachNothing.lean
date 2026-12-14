import VerifiedTalmud.Catalog
/-! 34b:12–13. A true flag marks a time-bound commandment. Count the verses that teach the same point. A single verse generalizes and two do not. -/
namespace Talmud.TwoVersesTeachNothing
open Catalog

def paragraph12 : List String := ["ותו", "מצות", "עשה", "שלא", "הזמן", "גרמא", "נשים", "חייבות", "מנלן", "דיליף", "ממורא", "מה", "מורא", "נשים", "חייבות", "אף", "כל", "מצות", "עשה", "שלא", "הזמן", "גרמא", "נשים", "חייבות"]
def paragraph13 : List String := ["ונילף", "מתלמוד", "תורה", "משום", "דהוה", "ליה", "תלמוד", "תורה", "ופריה", "ורביה", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדים"]

def words : List String := paragraph12 ++ paragraph13
abbrev womenObligated (timeBound : Bool) := !timeBound
abbrev teaches (sources : Nat) : Bool := sources == 1

theorem textualCase (t : Bool) :
    ((words.drop 11).take 13 = ["מה", "מורא", "נשים", "חייבות", "אף", "כל", "מצות", "עשה", "שלא", "הזמן", "גרמא", "נשים", "חייבות"]) ∧
    (womenObligated t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 34).take 11 = ["שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדים"]) ∧
    (teaches 1 = true ∧ teaches 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesTeachNothing
