import VerifiedTalmud.Catalog
/-! 58a:8. Index Av, Elul and Tishrei by zero, one and two. With a possible boundary at either later month, joining Av to Elul depends on which boundary is used. An animal must be on the same side as Elul under both possible new years. Among consecutive month numbers this isolates Elul itself. -/
namespace Talmud.BenAzzaisSeparateElulCohort
open Catalog

def words : List String := ["בכ\"ט", "באב", "וכו':", "בן", "עזאי", "לטעמיה", "דאמר", "האלולין", "מתעשרין", "בפני", "עצמן"]

abbrev same153 (boundary first second : Nat) := (first < boundary ↔ second < boundary)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 3).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 3 = ["בכ\"ט", "באב", "וכו':"] ∧
     (words.drop 3).take 3 = ["בן", "עזאי", "לטעמיה"]) ∧
    (¬ same153 1 0 1 ∧ same153 2 0 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 7).take 4 = ["האלולין", "מתעשרין", "בפני", "עצמן"]) ∧
    ((same153 1 1 m ∧ same153 2 1 m) ↔ m = 1) := by
  refine ⟨by decide, ?_⟩
  unfold same153; omega

end Talmud.BenAzzaisSeparateElulCohort
