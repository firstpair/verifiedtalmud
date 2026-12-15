import VerifiedTalmud.Catalog
/-! 21a:15. Restrict the model to the alternate report. Side denotes turning toward the side of the square and full means full damages. The second site is privately owned space opened to the public. Compare both classifications without assigning either to a speaker in this fragment. -/
namespace Talmud.TheRecessAndTheTurningAnimal
open Catalog

def words : List String := ["איכא", "דאמרי", "מחזרת", "כולי", "עלמא", "לא", "פליגי", "דחייבת", "כי", "פליגי", "במקצה", "מקום", "מרשותו", "לרשות", "הרבים"]

inductive Site where | side | recess deriving DecidableEq
open Site
abbrev full (privateRecess : Bool) (s : Site) := s = side ∨ privateRecess = true

theorem textualCase (p : Bool) :
    ((words.drop 2).take 6 = ["מחזרת", "כולי", "עלמא", "לא", "פליגי", "דחייבת"]) ∧
    (full p side) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Site) :
    ((words.drop 8).take 7 = ["כי", "פליגי", "במקצה", "מקום", "מרשותו", "לרשות", "הרבים"]) ∧
    ((full true s ∧ ¬ full false s) ↔ s = recess) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheRecessAndTheTurningAnimal
