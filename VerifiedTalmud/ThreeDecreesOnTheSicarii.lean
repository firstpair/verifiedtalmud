import VerifiedTalmud.Catalog
/-! 55b:14. Three: the first ordered death for one who did not kill, the middle a fine of four zuz, the last death for one who did kill. Under the first and the middle, since the owner resigned himself and transferred; not under the last. -/
namespace Talmud.ThreeDecreesOnTheSicarii
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "לא", "דנו", "בה", "דין", "סיקריקון", "קאמר", "דאמר", "רבי", "אסי", "ג'", "גזירות", "גזרו", "גזרתא", "קמייתא", "כל", "דלא", "קטיל", "ליקטלוהו", "מציעתא", "כל", "דקטיל", "לייתי", "ארבע", "זוזי", "בתרייתא", "כל", "דקטיל", "ליקטלוהו", "הלכך", "קמייתא", "ומציעתא", "כיון", "דקטלי", "אגב", "אונסיה", "גמר", "ומקני"]

abbrev saleValid (decree : Nat) : Bool := decree < 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["יהודה", "לא", "דנו"]) else
  if p = «rabbi-assi» then decide ((words.drop 10).take 2 = ["רבי", "אסי"]) else
  false

theorem textualCase (first middle last : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 3 = ["גזירות", "גזרו", "גזרתא"]) ∧
    (first = 1 → middle = 1 → last = 1 → first + middle + last = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 31).take 3 = ["הלכך", "קמייתא", "ומציעתא"]) ∧
    (saleValid 1 = true ∧ saleValid 2 = true ∧ saleValid 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDecreesOnTheSicarii
