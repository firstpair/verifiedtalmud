import VerifiedTalmud.Catalog
/-! 76a:17. For the theft penalty under discussion an act incapable of its ritual purpose fails the test. The objection assumes unfitness in the case presented. Given performance, an answer retaining Rabbi Shimon’s criterion needs a case in which the act is fit. -/
namespace Talmud.TheFitnessObjectionInTheTheftCase
open Catalog

def words : List String := ["מכדי", "שמעינן", "ליה", "לר\"ש", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "קדשים", "נמי", "שחיטה", "שאינה", "ראויה", "היא"]

abbrev counts266 (performed fit : Bool) := performed && fit

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["לר\"ש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 10 = ["שמעינן", "ליה", "לר\"ש", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]) ∧
    (counts266 p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 6 = ["קדשים", "נמי", "שחיטה", "שאינה", "ראויה", "היא"]) ∧
    (counts266 true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheFitnessObjectionInTheTheftCase
