import VerifiedTalmud.Catalog
/-! 29b:1. Use the preceding contrast on 29a between the school’s permission to measure flour and Shmuel’s personal prohibition. The conclusion here gives the latter priority. Compare only the two conflicting reports identified in the aligned explanation. -/
namespace Talmud.ShmuelsPracticalDirectiveAboutMeasurement
open Catalog

def words : List String := ["שמואל", "הלכה", "למעשה", "אתא", "לאשמועינן"]

abbrev teacher := «shmuel-(amora)»
inductive Source where | school | personal deriving DecidableEq
abbrev permits (s : Source) := s == .school
abbrev selected (practical : Bool) := if practical then Source.personal else .school

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["שמואל", "הלכה", "למעשה", "אתא", "לאשמועינן"]) ∧
    (teacher = «shmuel-(amora)» ∧ selected true = .personal ∧ permits (selected true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 4 = ["הלכה", "למעשה", "אתא", "לאשמועינן"]) ∧
    (permits (selected p) ≠ permits (selected (!p))) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShmuelsPracticalDirectiveAboutMeasurement
