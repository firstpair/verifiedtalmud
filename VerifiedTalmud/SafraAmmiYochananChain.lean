import VerifiedTalmud.Catalog
/-! 5b:11. Safra, Ammi. Yochanan. -/
namespace Talmud.SafraAmmiYochananChain
open Catalog

def words : List String := ["א\"ר", "ספרא", "א\"ר", "אמי", "א\"ר", "יוחנן"]

abbrev links5176 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 0).take 2 = ["א\"ר", "ספרא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["א\"ר", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["א\"ר", "ספרא", "א\"ר", "אמי"]) ∧
    (links5176 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 2 = ["א\"ר", "יוחנן"]) ∧
    (links5176 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SafraAmmiYochananChain
