import VerifiedTalmud.Catalog
/-! 96b:1. The first flag marks wood, the second his view. He permits a service vessel only of wood. Even he does not permit earthenware. -/
namespace Talmud.WoodButNotEarthenwareVessel
open Catalog

def words : List String := ["ואפי'", "ר'", "יוסי", "ברבי", "יהודה", "לא", "קאמר", "אלא", "דעץ", "אבל", "דחרס", "לא"]

abbrev serviceVessel (wood yoseiView : Bool) : Bool := yoseiView && wood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 1).take 4 = ["ר'", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 5).take 4 = ["לא", "קאמר", "אלא", "דעץ"]) ∧
    (serviceVessel true true = true ∧ serviceVessel w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 3 = ["אבל", "דחרס", "לא"]) ∧
    (serviceVessel false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WoodButNotEarthenwareVessel
