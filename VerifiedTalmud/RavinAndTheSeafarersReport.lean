import VerifiedTalmud.Catalog
/-! 39b:11. The flag marks the report of Ravin and the seafarers. They reported Rabbi Yoḥanan’s statement as Rav Huna son of Rav Yehoshua explained it. The report is what supports Rav Huna son of Rav Yehoshua; without it the definition gives no agreement. -/
namespace Talmud.RavinAndTheSeafarersReport
open Catalog

def words : List String := ["וכן", "כי", "אתא", "רבין", "וכל", "נחותי", "ימא", "אמרוה", "כרב", "הונא", "בריה", "דרב", "יהושע"]

abbrev agrees (ravinReport : Bool) (p : Person) : Bool := ravinReport && decide (p = «rav-huna-b-r-yehoshua»)

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 3).take 1 = ["רבין"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 8).take 5 = ["כרב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 1).take 6 = ["כי", "אתא", "רבין", "וכל", "נחותי", "ימא"]) ∧
    (agrees true «rav-huna-b-r-yehoshua» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 7).take 6 = ["אמרוה", "כרב", "הונא", "בריה", "דרב", "יהושע"]) ∧
    (agrees false «rav-huna-b-r-yehoshua» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinAndTheSeafarersReport
