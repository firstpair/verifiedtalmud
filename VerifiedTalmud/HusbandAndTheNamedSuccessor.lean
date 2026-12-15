import VerifiedTalmud.Catalog
/-! 95b:4. Assume the recipient married after the gift and died leaving the modeled balance. Record the husband’s share and the successor’s share. In the comparison assume the named successor would otherwise take the entire residue and no third claim intervenes. -/
namespace Talmud.HusbandAndTheNamedSuccessor
open Catalog

def words : List String := ["אמר", "אביי", "נכסי", "ליך", "ואחריך", "לפלוני", "ועמדה", "וניסת", "בעל", "לוקח", "הוי", "ואין", "לאחריך", "במקום", "בעל", "כלום"]

abbrev allocation (remaining : Nat) (buyer : Bool) := if buyer then (remaining,0) else (0,remaining)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 11 = ["אמר", "אביי", "נכסי", "ליך", "ואחריך", "לפלוני", "ועמדה", "וניסת", "בעל", "לוקח", "הוי"] ∧
     (words.drop 11).take 5 = ["ואין", "לאחריך", "במקום", "בעל", "כלום"]) ∧
    ((allocation n true).2 = 0 ∧ (allocation n true).1 = n) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 8 = ["בעל", "לוקח", "הוי", "ואין", "לאחריך", "במקום", "בעל", "כלום"]) ∧
    (allocation n true ≠ allocation n false ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [allocation]; omega

end Talmud.HusbandAndTheNamedSuccessor
