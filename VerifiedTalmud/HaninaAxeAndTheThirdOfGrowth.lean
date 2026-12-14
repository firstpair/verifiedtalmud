import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:15–16. The proof needs the “gathering” festival to mean harvest; Rabbi Ḥanina reads it as gathering the waste of threshing floor and winepress, so the proof fails. He reads “for three years” as “for a third”; the model records that a third taken three times makes the whole. -/
namespace Talmud.HaninaAxeAndTheThirdOfGrowth
open Catalog

def paragraph15 : List String := ["א\"ר", "זירא", "הא", "מילתא", "הואי", "בידן", "ואתא", "רבי", "חנינא", "שדא", "ביה", "נרגא"]
def paragraph16 : List String := ["אלא", "מנלן", "כדתניא", "רבי", "יונתן", "בן", "יוסף", "אומר", "(ויקרא", "כה,", "כא)", "ועשת", "את", "התבואה", "לשלש", "השנים"]

def words : List String := paragraph15 ++ paragraph16
abbrev proofStands (asifMeansHarvest asifMeansWaste : Bool) := asifMeansHarvest && !asifMeansWaste

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 8).take 1 = ["חנינא"]) else
  if p = «rabbi-yonatan-b-yosef» then decide ((words.drop 16).take 3 = ["יונתן", "בן", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan-b-yosef» = true ∧
     (words.drop 6).take 6 = ["ואתא", "רבי", "חנינא", "שדא", "ביה", "נרגא"]) ∧
    (proofStands true true = false ∧ proofStands true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (whole third : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan-b-yosef» = true ∧
     (words.drop 26).take 2 = ["לשלש", "השנים"]) ∧
    (whole = 3 → third = 1 → 3 * third = whole) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HaninaAxeAndTheThirdOfGrowth
