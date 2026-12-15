import VerifiedTalmud.Catalog
/-! 83b:3. Rav Yehuda reports Rav’s rule. The pair gives transmitter and source, and the test concerns the Paschal offering described in the edition. The neck sinews alone are excepted in the quoted classification. -/
namespace Talmud.NeckSinewsAndThePaschalLamb
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "רב", "כל", "הגידין", "בשר", "חוץ", "מגידי", "צואר"]

abbrev transmission : Person × Person := («rav-yehudah-b-yechezkel»,«rav»)
abbrev countsAsMeat (neck : Bool) := !neck

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["א\"ר", "יהודה", "אמר", "רב", "כל", "הגידין", "בשר"]) ∧
    (transmission = («rav-yehudah-b-yechezkel»,«rav») ∧ countsAsMeat false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["חוץ", "מגידי", "צואר"]) ∧
    (countsAsMeat n = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NeckSinewsAndThePaschalLamb
