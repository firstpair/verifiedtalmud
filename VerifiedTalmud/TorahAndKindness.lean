import VerifiedTalmud.Catalog
/-! 5a:24. A tanna before Rabbi Yochanan. Torah and kindness. -/
namespace Talmud.TorahAndKindness
open Catalog

def words : List String := ["תני", "תנא", "קמיה", "דר'", "יוחנן", "כל", "העוסק", "בתורה", "ובגמילות", "חסדים"]

abbrev both3634 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["דר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["תני", "תנא", "קמיה"]) ∧
    (both3634 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["כל", "העוסק", "בתורה", "ובגמילות", "חסדים"]) ∧
    (both3634 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahAndKindness
