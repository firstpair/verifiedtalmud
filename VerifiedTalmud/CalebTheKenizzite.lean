import VerifiedTalmud.Catalog
/-! 12a:1. The verse supports it. The Kenizzite. -/
namespace Talmud.CalebTheKenizzite
open Catalog

def words : List String := ["דיקא", "נמי", "דכתיב", "(יהושע", "יד,", "ו)", "הקניזי", "ש\"מ"]

abbrev epithet3588 : String := "the Kenizzite"

def inPassage (p : Person) : Bool :=
  if p = «caleb» then decide ((words.drop 6).take 1 = ["הקניזי"]) else
  false

theorem textualCase  :
    (inPassage «caleb» = true ∧
     (words.drop 0).take 3 = ["דיקא", "נמי", "דכתיב"]) ∧
    (epithet3588 = "the Kenizzite") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «caleb» = true ∧
     (words.drop 6).take 2 = ["הקניזי", "ש\"מ"]) ∧
    (epithet3588 = "the Kenizzite") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalebTheKenizzite
