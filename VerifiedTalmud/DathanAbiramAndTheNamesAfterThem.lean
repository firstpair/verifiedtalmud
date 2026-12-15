import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 109b:15. The glosses treat Dathan and Abiram separately before turning to On. Distinguish Pelet and Reuben without treating the order of the wordplay as a genealogy. -/
namespace Talmud.DathanAbiramAndTheNamesAfterThem
open Catalog

def words : List String := ["דתן", "שעבר", "על", "דת", "אל", "אבירם", "שאיבר", "עצמו", "מעשות", "תשובה", "ואון", "שישב", "באנינות", "פלת", "שנעשו", "לו", "פלאות", "בן", "ראובן", "בן", "שראה", "והבין"]

abbrev individuals64 := [«dathan»,«aviram1»,«on-the-son-of-pelet»]
abbrev relatives64 := [«pelet-father-of-on»,«reuben»]

def inPassage (p : Person) : Bool :=
  if p = «dathan» then decide ((words.drop 0).take 1 = ["דתן"]) else
  if p = «aviram1» then decide ((words.drop 5).take 1 = ["אבירם"]) else
  if p = «on-the-son-of-pelet» then decide ((words.drop 10).take 1 = ["ואון"]) else
  if p = «pelet-father-of-on» then decide ((words.drop 13).take 1 = ["פלת"]) else
  if p = «reuben» then decide ((words.drop 18).take 1 = ["ראובן"]) else
  false

theorem textualCase  :
    (inPassage «dathan» = true ∧
     inPassage «aviram1» = true ∧
     inPassage «on-the-son-of-pelet» = true ∧
     inPassage «pelet-father-of-on» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 0).take 13 = ["דתן", "שעבר", "על", "דת", "אל", "אבירם", "שאיבר", "עצמו", "מעשות", "תשובה", "ואון", "שישב", "באנינות"]) ∧
    (individuals64.length = 3 ∧ individuals64.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «dathan» = true ∧
     inPassage «aviram1» = true ∧
     inPassage «on-the-son-of-pelet» = true ∧
     inPassage «pelet-father-of-on» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 13).take 9 = ["פלת", "שנעשו", "לו", "פלאות", "בן", "ראובן", "בן", "שראה", "והבין"]) ∧
    ((individuals64 ++ relatives64).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DathanAbiramAndTheNamesAfterThem
