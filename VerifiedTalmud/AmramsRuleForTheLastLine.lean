import VerifiedTalmud.Catalog
/-! 162a:1. Represent each line as one string and exclude the final line from independent evidence. The earlier occurrence is in the body. Repetition at the end adds no evidentiary weight. -/
namespace Talmud.AmramsRuleForTheLastLine
open Catalog

def words : List String := ["אמר", "רב", "עמרם", "לפי", "שאין", "למדין", "משיטה", "אחרונה"]

def usable (lines : List String) := lines.dropLast

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 2 = ["רב", "עמרם"]) else
  false

theorem textualCase (body : List String) (x y : String) :
    (inPassage «rav-amram» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "עמרם", "לפי", "שאין", "למדין", "משיטה", "אחרונה"]) ∧
    (usable (body ++ [x]) = usable (body ++ [y])) := by
  refine ⟨by decide, ?_⟩
  simp [usable]

theorem consequence (body : List String) (x : String) :
    (inPassage «rav-amram» = true ∧
     (words.drop 3).take 5 = ["לפי", "שאין", "למדין", "משיטה", "אחרונה"]) ∧
    (x ∈ usable (body ++ [x]) ↔ x ∈ body) := by
  refine ⟨by decide, ?_⟩
  simp [usable]

end Talmud.AmramsRuleForTheLastLine
