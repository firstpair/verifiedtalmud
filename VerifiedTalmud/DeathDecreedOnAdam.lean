import VerifiedTalmud.Catalog
/-! 75b:1. The flag says whether he is mortal. On Adam, showing he was human and not a god. -/
namespace Talmud.DeathDecreedOnAdam
open Catalog

def words : List String := ["וקנסתי", "מיתה", "על", "אדם", "הראשון"]

abbrev divine2486 (mortal : Bool) : Bool := !mortal

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 2).take 3 = ["על", "אדם", "הראשון"]) else
  false

theorem textualCase  :
    (inPassage «adam» = true ∧
     (words.drop 0).take 2 = ["וקנסתי", "מיתה"]) ∧
    (divine2486 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «adam» = true ∧
     (words.drop 2).take 3 = ["על", "אדם", "הראשון"]) ∧
    (divine2486 true = false ∧ divine2486 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathDecreedOnAdam
