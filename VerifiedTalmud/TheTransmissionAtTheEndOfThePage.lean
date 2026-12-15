import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 101a:24. The question is followed by Rabbi Ya’akov reporting Rabbi Yohanan. The transmitter is identified locally because the text supplies no patronymic. The assigned passage ends at the cited authority. Do not attribute any substantive answer from these words alone. -/
namespace Talmud.TheTransmissionAtTheEndOfThePage
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "א\"ר", "יעקב", "אמר", "ר'", "יוחנן"]

abbrev report76 := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-bava-metzia-101a» then decide ((words.drop 4).take 1 = ["יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-bava-metzia-101a» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["מאי", "הוי", "עלה", "א\"ר", "יעקב", "אמר", "ר'", "יוחנן"]) ∧
    (report76[1]? = some "יעקב" ∧ report76[2]? = some "אמר" ∧ report76[4]? = some "יוחנן") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-bava-metzia-101a» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["יעקב", "אמר", "ר'", "יוחנן"]) ∧
    (words.getLast? = some "יוחנן" ∧ words.drop (words.idxOf "יוחנן" + 1) = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTransmissionAtTheEndOfThePage
