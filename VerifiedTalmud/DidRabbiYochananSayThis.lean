import VerifiedTalmud.Catalog
/-! 9a:14. The Gemara challenges. Rabbi Yochanan’s statement is questioned. -/
namespace Talmud.DidRabbiYochananSayThis
open Catalog

def words : List String := ["ומי", "א\"ר", "יוחנן", "הכי"]

abbrev challenged3535 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 1 = ["ומי"]) ∧
    (challenged3535 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 1 = ["הכי"]) ∧
    (challenged3535 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DidRabbiYochananSayThis
