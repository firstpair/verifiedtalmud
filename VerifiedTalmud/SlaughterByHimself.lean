import VerifiedTalmud.Catalog
/-! 34a:10. Said. By himself. -/
namespace Talmud.SlaughterByHimself
open Catalog

def words : List String := ["רבה", "אמר", "לעולם", "בטובח", "על", "ידי", "עצמו"]

abbrev self5161 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 2 = ["רבה", "אמר"]) ∧
    (self5161 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 5 = ["לעולם", "בטובח", "על", "ידי", "עצמו"]) ∧
    (self5161 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterByHimself
