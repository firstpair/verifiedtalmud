import VerifiedTalmud.Catalog
/-! 75a:16. Some of your honor, not all of it: Joshua’s share is less than Moses’. Level 2 is the sun, 1 the moon: Moses’ face was like the sun, Joshua’s like the moon. -/
namespace Talmud.FacesOfMosesAndJoshua
open Catalog

def words : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(במדבר", "כז,", "כ)", "ונתתה", "מהודך", "עליו", "ולא", "כל", "הודך", "זקנים", "שבאותו", "הדור", "אמרו", "פני", "משה", "כפני", "חמה", "פני", "יהושע", "כפני", "לבנה", "אוי", "לה", "לאותה", "בושה", "אוי", "לה", "לאותה", "כלימה"]

abbrev brightness (p : Person) : Nat := if p = «moses» then 2 else if p = «joshua» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 17).take 2 = ["פני", "משה"]) else
  if p = «joshua» then decide ((words.drop 21).take 2 = ["פני", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 7).take 6 = ["ונתתה", "מהודך", "עליו", "ולא", "כל", "הודך"]) ∧
    (brightness «joshua» < brightness «moses») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 17).take 8 = ["פני", "משה", "כפני", "חמה", "פני", "יהושע", "כפני", "לבנה"]) ∧
    (brightness «moses» = 2 ∧ brightness «joshua» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FacesOfMosesAndJoshua
