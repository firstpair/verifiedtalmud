import VerifiedTalmud.Catalog
/-! 91a:2. Rav Yehuda reports Shmuel’s distinction. Both sinews are prohibited. Liability in the passage distinguishes the inner one by the bone from the outer one by the flesh. Among these two cases, prohibition without liability uniquely identifies the outer sinew. -/
namespace Talmud.TwoSinewsInShmuelsTeaching
open Catalog

def words : List String := ["רבינא", "אמר", "לא", "נצרכא", "אלא", "לכדרב", "יהודה", "אמר", "שמואל", "דאמר", "רב", "יהודה", "אמר", "שמואל", "שני", "גידין", "הן", "פנימי", "סמוך", "לעצם", "אסור", "וחייבין", "עליו", "חיצון", "סמוך", "לבשר", "אסור", "ואין", "חייבין", "עליו"]

def status (inner : Bool) := (true, inner)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 3 = ["שני", "גידין", "הן"] ∧
     (words.drop 17).take 6 = ["פנימי", "סמוך", "לעצם", "אסור", "וחייבין", "עליו"] ∧
     (words.drop 23).take 7 = ["חיצון", "סמוך", "לבשר", "אסור", "ואין", "חייבין", "עליו"]) ∧
    ((status i).1 = true ∧ (status i).2 = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["חיצון", "סמוך", "לבשר", "אסור", "ואין", "חייבין", "עליו"]) ∧
    (status i = (true,false) ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoSinewsInShmuelsTeaching
