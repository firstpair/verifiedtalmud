import VerifiedTalmud.Catalog
/-! 78b:16. Each flag records whether the seized animal is returned in the case of one teaching. This is why the difficulty remains for Shmuel, who does not adopt the distinction. -/
namespace Talmud.ReturningLevyDistinction
open Catalog

def words : List String := ["בשלמא", "לרב", "לא", "קשיא", "כאן", "באנגריא", "חוזרת", "כאן", "באנגריא", "שאינה", "חוזרת", "אלא", "לשמואל", "קשיא"]

abbrev resolves (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["לשמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 7 = ["כאן", "באנגריא", "חוזרת", "כאן", "באנגריא", "שאינה", "חוזרת"]) ∧
    (resolves a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 3 = ["אלא", "לשמואל", "קשיא"]) ∧
    (resolves a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReturningLevyDistinction
