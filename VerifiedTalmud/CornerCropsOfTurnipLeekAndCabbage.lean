import VerifiedTalmud.Catalog
/-! 56b:10. Rabbi Yosei is taken as the Tanna Rabbi Yosei ben Ḥalafta. The first baraita lists turnips and cabbage; he adds leeks. Plain ר"ש in a baraita is taken as Rabbi Shimon bar Yoḥai. The other baraita lists turnips and leeks and he adds cabbage, so the two Tannaim end with the same three crops. -/
namespace Talmud.CornerCropsOfTurnipLeekAndCabbage
open Catalog

def words : List String := ["ת\"ר", "בראשונה", "היו", "נותנין", "פיאה", "ללפת", "ולכרוב", "ר'", "יוסי", "אומר", "אף", "לקפלוט", "ותני'", "אידך", "היו", "נותנין", "פיאה", "ללפת", "ולקפלוט", "ר\"ש", "אומר", "אף", "לכרוב"]

abbrev givesCorner (crops : List String) (crop : String) : Bool := crops.contains crop
abbrev firstBaraita : List String := ["turnip", "cabbage"]
abbrev yoseiList : List String := firstBaraita ++ ["leek"]
abbrev secondBaraita : List String := ["turnip", "leek"]
abbrev shimonList : List String := secondBaraita ++ ["cabbage"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 5 = ["ר'", "יוסי", "אומר", "אף", "לקפלוט"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 4 = ["ר\"ש", "אומר", "אף", "לכרוב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["ר'", "יוסי", "אומר", "אף", "לקפלוט"]) ∧
    (givesCorner yoseiList "leek" = true ∧ givesCorner firstBaraita "leek" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["ר\"ש", "אומר", "אף", "לכרוב"]) ∧
    (∀ c ∈ ["turnip", "leek", "cabbage"], givesCorner shimonList c = givesCorner yoseiList c ∧ givesCorner shimonList c = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CornerCropsOfTurnipLeekAndCabbage
