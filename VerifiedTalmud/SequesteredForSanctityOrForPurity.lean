import VerifiedTalmud.Catalog
/-! 8b:1. The first flag says the sequestering is for sanctity, the second that it is for purity. The High Priest is set apart for sanctity, so his brethren may touch him; the priest of the red heifer is set apart for purity, so they may not. The Gemara assigns this baraita to Rabbi Meir or Rabbi Yosei, since Rabbi Ḥanina Segan HaKohanim would also require purity of the High Priest. Touching is allowed only when the separation serves sanctity and not purity. -/
namespace Talmud.SequesteredForSanctityOrForPurity
open Catalog

def words : List String := ["שזה", "פרישתו", "לקדושה", "ואחיו", "הכהנים", "נוגעין", "בו", "וזה", "פרישתו", "לטהרה", "ואין", "אחיו", "הכהנים", "נוגעין", "בו", "כמאן", "או", "ר\"מ", "או", "רבי", "יוסי", "דאי", "ר'", "חנינא", "סגן", "הכהנים", "הא", "איכא", "נמי", "הא"]

abbrev brethrenMayTouch (forSanctity forPurity : Bool) : Bool := forSanctity && !forPurity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 23).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 0).take 7 = ["שזה", "פרישתו", "לקדושה", "ואחיו", "הכהנים", "נוגעין", "בו"]) ∧
    (brethrenMayTouch true false = true ∧ brethrenMayTouch false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 7).take 8 = ["וזה", "פרישתו", "לטהרה", "ואין", "אחיו", "הכהנים", "נוגעין", "בו"]) ∧
    (brethrenMayTouch a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SequesteredForSanctityOrForPurity
