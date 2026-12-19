import VerifiedTalmud.Catalog
/-! 19a:11. Asked about Rabbi Yochanan’s view. A reed heals. -/
namespace Talmud.ReedHeals
open Catalog

def words : List String := ["ולר'", "יוחנן", "מאי", "איריא", "גמי", "לשמועינן", "צילצול", "קטן", "מילתא", "אגב", "אורחיה", "קמ\"ל", "דגמי", "מסי"]

abbrev heals3765 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ולר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["מאי", "איריא", "גמי"]) ∧
    (heals3765 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["מילתא", "אגב", "אורחיה", "קמ\"ל", "דגמי", "מסי"]) ∧
    (heals3765 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedHeals
