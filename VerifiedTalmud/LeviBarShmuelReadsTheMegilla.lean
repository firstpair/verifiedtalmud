import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:22. Levi bar Shmuel was the reader; the paragraph begins the incident, whose ruling follows in the next paragraph. He read before Rav Yehuda (bar Yeḥezkel, the catalog’s plain Rav Yehuda), who is the hearer; the flag marks reading before the teacher. -/
namespace Talmud.LeviBarShmuelReadsTheMegilla
open Catalog

def words : List String := ["לוי", "בר", "שמואל", "הוה", "קא", "קרי", "קמיה", "דרב", "יהודה", "במגילה"]

abbrev readsMegilla (p : Person) : Bool := decide (p = «levi-b-shmuel»)
abbrev hearer : Person := «rav-yehudah-b-yechezkel»
abbrev reading (reader : Person) (beforeTeacher : Bool) : Bool := readsMegilla reader && beforeTeacher

def inPassage (p : Person) : Bool :=
  if p = «levi-b-shmuel» then decide ((words.drop 0).take 3 = ["לוי", "בר", "שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-shmuel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 6 = ["לוי", "בר", "שמואל", "הוה", "קא", "קרי"]) ∧
    (readsMegilla «levi-b-shmuel» = true ∧ readsMegilla «rav-yehudah-b-yechezkel» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-shmuel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["קמיה", "דרב", "יהודה", "במגילה"]) ∧
    (hearer = «rav-yehudah-b-yechezkel» ∧ reading «levi-b-shmuel» true = true ∧ reading «levi-b-shmuel» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviBarShmuelReadsTheMegilla
