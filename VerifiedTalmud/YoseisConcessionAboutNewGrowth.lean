import VerifiedTalmud.Catalog
/-! 48b:20. The baraita continues on 49a. It permits what grows after planting an orla nut, layering a shoot, or grafting. The predicate records coverage by these examples. Both methods involving a tree remain within the concession. The rule concerns the resulting growth, without settling the later comparison to idolatry. -/
namespace Talmud.YoseisConcessionAboutNewGrowth
open Catalog

def words : List String := ["ותניא", "נמי", "הכי", "מודה", "רבי", "יוסי"]

abbrev permitted211 (nut layer graft : Bool) := nut || layer || graft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["ותניא", "נמי", "הכי", "מודה", "רבי", "יוסי"]) ∧
    (permitted211 true false false ∧ permitted211 false true false ∧ permitted211 false false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 3 = ["מודה", "רבי", "יוסי"]) ∧
    (permitted211 false l g = true ↔ l = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases g <;> decide

end Talmud.YoseisConcessionAboutNewGrowth
