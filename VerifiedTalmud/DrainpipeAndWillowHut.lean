import VerifiedTalmud.Catalog
/-! 6a:13. Source 0 is a drainpipe, 1 dripping from a roof, 2 dripping from a hut roofed with willows. The attribution comes from one version of the tradition. He includes the willow hut and ruled so in practice. -/
namespace Talmud.DrainpipeAndWillowHut
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "רב", "נחמן", "אחזיק", "לשפכי", "אחזיק", "לנטפי", "לנטפי", "אחזיק", "לשפכי", "אבל", "לצריפא", "דאורבני", "לא", "רב", "יוסף", "אמר", "אפילו", "צריפא", "דאורבני", "עבד", "רב", "יוסף", "עובדא", "בצריפא", "דאורבני"]

abbrev acquired (source : Nat) (yosefView : Bool) : Bool := source ≤ 1 || yosefView

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 7 = ["אחזיק", "לשפכי", "אחזיק", "לנטפי", "לנטפי", "אחזיק", "לשפכי"]) ∧
    (acquired 0 false = true ∧ acquired 1 false = true ∧ acquired 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 6 = ["רב", "יוסף", "אמר", "אפילו", "צריפא", "דאורבני"]) ∧
    (acquired 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrainpipeAndWillowHut
