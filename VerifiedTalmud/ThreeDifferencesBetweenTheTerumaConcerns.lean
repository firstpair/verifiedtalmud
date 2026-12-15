import VerifiedTalmud.Catalog
/-! 58a:2. Use the aligned explanation of acceptance of defects, transfer to agents and departure with both sets of agents. Track only these two concerns. Treat the two ways of leaving the family household as alternative grounds. -/
namespace Talmud.ThreeDifferencesBetweenTheTerumaConcerns
open Catalog

def words : List String := ["מכדי", "בין", "למר", "ובין", "למר", "לא", "אכלה", "מאי", "בינייהו", "איכא", "בינייהו", "קבל", "מסר", "והלך:"]

abbrev sharing (transferred accompanied : Bool) := !(transferred || accompanied)
abbrev annulment (accepted : Bool) := !accepted

theorem textualCase (a t w : Bool) :
    ((words.drop 0).take 7 = ["מכדי", "בין", "למר", "ובין", "למר", "לא", "אכלה"] ∧
     (words.drop 11).take 3 = ["קבל", "מסר", "והלך:"]) ∧
    (sharing t w = true ∧ annulment a = false ↔ a = true ∧ t = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> cases w <;> decide

theorem consequence (a t w : Bool) :
    ((words.drop 9).take 5 = ["איכא", "בינייהו", "קבל", "מסר", "והלך:"]) ∧
    (sharing t w = false ∧ annulment a = true ↔ a = false ∧ (t = true ∨ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> cases w <;> decide

end Talmud.ThreeDifferencesBetweenTheTerumaConcerns
