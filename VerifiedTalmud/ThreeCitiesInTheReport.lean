import VerifiedTalmud.Catalog
/-! 3b:17. The statement continues on 4a with the three cities described as walled since Joshua’s time. Distinguish walls already present in a period from their being built personally by its leader. This is the distinction raised by the following question. -/
namespace Talmud.ThreeCitiesInTheReport
open Catalog

def words : List String := ["ואמר", "ריב\"ל"]

abbrev cities689 := ["Lod","Ono","Gei HeHarashim"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 2 = ["ואמר", "ריב\"ל"]) ∧
    (cities689.length = 3 ∧ "Lod" ∈ cities689 ∧ "Ono" ∈ cities689 ∧ "Gei HeHarashim" ∈ cities689) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 2 = ["ואמר", "ריב\"ל"]) ∧
    (∃ builtByLeader : Bool, cities689.length = 3 ∧ builtByLeader = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨false,rfl,rfl⟩

end Talmud.ThreeCitiesInTheReport
