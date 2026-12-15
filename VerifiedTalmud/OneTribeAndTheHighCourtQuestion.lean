import VerifiedTalmud.Catalog
/-! 5b:10. Fix the High Court ruling. Only the single-tribe case is raised here. An empty list means outside this question. The question presents both possibilities. True denotes bringing an offering, and neither answer is selected here. -/
namespace Talmud.OneTribeAndTheHighCourtQuestion
open Catalog

def words : List String := ["איבעיא", "להו", "שבט", "אחד", "שעשה", "בהוראת", "בית", "דין", "הגדול", "לרבי", "שמעון", "מי", "מייתי", "או", "לא"]

abbrev asked (tribes : Nat) (highCourt : Bool) := tribes = 1 ∧ highCourt = true
abbrev candidates (tribes : Nat) (highCourt : Bool) := if decide (asked tribes highCourt) then [true,false] else []

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["שבט", "אחד", "שעשה", "בהוראת", "בית", "דין", "הגדול"]) ∧
    (candidates n true ≠ [] ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [candidates, asked]

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["לרבי", "שמעון", "מי", "מייתי", "או", "לא"]) ∧
    (true ∈ candidates 1 true ∧ false ∈ candidates 1 true ∧ candidates 1 false = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneTribeAndTheHighCourtQuestion
