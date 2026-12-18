import VerifiedTalmud.Catalog
/-! 44a:11. The flag says whether both statements address the same matter. It is not difficult; they address different matters. -/
namespace Talmud.YoursSayTheirs
open Catalog

def words : List String := ["ומי", "א\"ר", "יוחנן", "הכי", "והא\"ר", "יוחנן", "דלכון", "אמרי", "דלהון", "היא", "ל\"ק"]

abbrev contradiction2791 (sameSubject : Bool) : Bool := sameSubject

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["ומי", "א\"ר", "יוחנן", "הכי"]) ∧
    (contradiction2791 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["דלכון", "אמרי", "דלהון", "היא", "ל\"ק"]) ∧
    (contradiction2791 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoursSayTheirs
