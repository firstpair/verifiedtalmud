import VerifiedTalmud.Catalog
/-! 57b:9. Compare the prefixed form in the citation with the unprefixed noun in the question. The aligned edition interprets the expression as a packet of spices. Record his proposal without resolving subsequent objections. -/
namespace Talmud.YosefsProposedGlossForTotefet
open Catalog

def words : List String := ["לא", "בטוטפת:", "מאי", "טוטפת", "א\"ר", "יוסף", "חומרתא", "דקטיפתא"]

abbrev interpreter := «rav-yosef-b-chiyya»
abbrev lemma := words[1]?
abbrev question := words[3]?
abbrev gloss := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["לא", "בטוטפת:", "מאי", "טוטפת"]) ∧
    (lemma = some "בטוטפת:" ∧ question = some "טוטפת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 4 = ["א\"ר", "יוסף", "חומרתא", "דקטיפתא"]) ∧
    (interpreter = «rav-yosef-b-chiyya» ∧ gloss = ["חומרתא","דקטיפתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefsProposedGlossForTotefet
