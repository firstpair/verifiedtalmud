import VerifiedTalmud.Catalog
/-! 31a:6. Hold resignation from tax collection fixed. Rav Yosef cites a continuing bar. Rabba’s revision restores ordinary status, leaving independent conditions intact. -/
namespace Talmud.ResignationAndTheRevisedTeaching
open Catalog

def words : List String := ["רב", "יוסף", "אמר", "תנינא", "פירש", "אין", "מקבלין", "אותו", "רבה", "אמר", "תנינא", "חזרו", "לומר", "פירש", "הרי", "הוא", "ככל", "אדם:"]

abbrev readmit (revised ordinaryEligible : Bool) := revised && ordinaryEligible

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["רבה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 8 = ["רב", "יוסף", "אמר", "תנינא", "פירש", "אין", "מקבלין", "אותו"]) ∧
    (readmit false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 10 = ["רבה", "אמר", "תנינא", "חזרו", "לומר", "פירש", "הרי", "הוא", "ככל", "אדם:"]) ∧
    (readmit true e ≠ readmit false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ResignationAndTheRevisedTeaching
