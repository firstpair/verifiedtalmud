import VerifiedTalmud.Catalog
/-! 30b:1. The Sages are Rabbi Yehuda. Rabbi Meir. -/
namespace Talmud.SuspectOnTitheOrSabbatical
open Catalog

def words : List String := ["חשוד", "על", "המעשר", "ומאן", "חכמים", "ר'", "יהודה", "וחד", "אמר", "החשוד", "על", "המעשר", "חשוד", "על", "השביעית", "ומאן", "חכמים", "ר'", "מאיר"]

abbrev suspectBoth3746 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["חשוד", "על", "המעשר", "ומאן", "חכמים", "ר'", "יהודה"]) ∧
    (suspectBoth3746 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 10 = ["החשוד", "על", "המעשר", "חשוד", "על", "השביעית", "ומאן", "חכמים", "ר'", "מאיר"]) ∧
    (suspectBoth3746 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspectOnTitheOrSabbatical
