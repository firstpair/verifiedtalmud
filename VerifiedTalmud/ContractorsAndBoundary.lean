import VerifiedTalmud.Catalog
/-! 12a:1. A true flag marks work inside the town boundary. Location relative to the boundary is the only factor in the statement. -/
namespace Talmud.ContractorsAndBoundary
open Catalog

def words : List String := ["אמר", "שמואל", "מקבלי", "קיבולת", "בתוך", "התחום", "אסור", "חוץ", "לתחום", "מותר"]

abbrev allowed (inside : Bool) := !inside

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["בתוך", "התחום", "אסור", "חוץ", "לתחום", "מותר"]) ∧
    (allowed i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["מקבלי", "קיבולת", "בתוך", "התחום", "אסור"]) ∧
    (allowed a = allowed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ContractorsAndBoundary
