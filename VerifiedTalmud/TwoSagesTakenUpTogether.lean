import VerifiedTalmud.Catalog
/-! 25a:24. Keep the written name of Rav Hamnuna without resolving numbered namesakes. The first three tokens identify Rabba bar Huna. The aligned account understands the destination as Eretz Yisrael. Check the joint wording and order only. -/
namespace Talmud.TwoSagesTakenUpTogether
open Catalog

def words : List String := ["כי", "נח", "נפשי'", "דרבה", "בר", "הונא", "ורב", "המנונא", "אסקינהו", "להתם"]

abbrev firstSage := «rabbah-b-rav-huna»
abbrev namesInReport := (words.drop 3).take 5
abbrev ascent := words.drop 8

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 3).take 3 = ["דרבה", "בר", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 3).take 5 = ["דרבה", "בר", "הונא", "ורב", "המנונא"]) ∧
    (firstSage = «rabbah-b-rav-huna» ∧ namesInReport.take 3 = ["דרבה","בר","הונא"] ∧ namesInReport.drop 3 = ["ורב","המנונא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 4 = ["ורב", "המנונא", "אסקינהו", "להתם"]) ∧
    (words.reverse.take 2 = ascent.reverse ∧ ascent = ["אסקינהו","להתם"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSagesTakenUpTogether
