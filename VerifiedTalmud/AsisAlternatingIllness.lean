import VerifiedTalmud.Catalog
/-! 36b:25. The list records entries in narrative order. The exchange with Sheila after Rav’s death in the preceding paragraphs identifies the earlier Rav Asi. After the two described entries the only remaining event in this transcription is Rav Asi’s death. -/
namespace Talmud.AsisAlternatingIllness
open Catalog

def words : List String := ["חלש", "רב", "אסי", "עיילוה", "בחמימי", "אפקוה", "מקרירי", "עיילוה", "בקרירי", "אפקוה", "מחמימי", "נח", "נפשיה", "דרב", "אסי"]

inductive Phase where | hot | cold | died deriving DecidableEq
abbrev course : List Phase := [.hot, .cold, .died]

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 1).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     (words.drop 3).take 4 = ["עיילוה", "בחמימי", "אפקוה", "מקרירי"] ∧
     (words.drop 7).take 4 = ["עיילוה", "בקרירי", "אפקוה", "מחמימי"]) ∧
    (course.take 2 = [.hot, .cold]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-assi» = true ∧
     (words.drop 11).take 4 = ["נח", "נפשיה", "דרב", "אסי"]) ∧
    (course.drop 2 = [.died]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsisAlternatingIllness
