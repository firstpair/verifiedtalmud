import VerifiedTalmud.Catalog
/-! 136b:1. Does not follow Rabbi Ilai. Disagreement flagged. -/
namespace Talmud.IlaiGentileWool
open Catalog

def words : List String := ["דלא", "כר'", "אלעאי"]

abbrev matchesIlai4440 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 1).take 2 = ["כר'", "אלעאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 0).take 3 = ["דלא", "כר'", "אלעאי"]) ∧
    (matchesIlai4440 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 0).take 3 = ["דלא", "כר'", "אלעאי"]) ∧
    (matchesIlai4440 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IlaiGentileWool
