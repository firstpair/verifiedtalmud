import VerifiedTalmud.Catalog
/-! 10b:1. The flag says whether a wound is common. Here a wound is common. -/
namespace Talmud.WoundCommonOrNot
open Catalog

def words : List String := ["מתקיף", "לה", "ר'", "אלעאי", "וכי", "מה", "בין", "זו", "לבתולה", "שדמיה", "טהורין", "א\"ל", "ר'", "זירא", "זו", "שירפה", "מצוי", "וזו", "אין", "שירפה", "מצוי"]

abbrev pure3703 (woundCommon : Bool) : Bool := !woundCommon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 2).take 2 = ["ר'", "אלעאי"]) else
  if p = «rav-zera» then decide ((words.drop 12).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 7 = ["וכי", "מה", "בין", "זו", "לבתולה", "שדמיה", "טהורין"]) ∧
    (pure3703 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 14).take 7 = ["זו", "שירפה", "מצוי", "וזו", "אין", "שירפה", "מצוי"]) ∧
    (pure3703 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoundCommonOrNot
