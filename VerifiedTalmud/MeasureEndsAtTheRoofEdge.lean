import VerifiedTalmud.Catalog
/-! 42b:6–7. The first flag says his limit ends at the edge of a roof, the second that he would carry by throwing. In the city Rav Huna allows carrying only by pulling; where the measure ends at the roof edge he may carry in the whole house. The edge of the roof is seen as coming down to form a partition, so there is no fear that he will be drawn past his limit. -/
namespace Talmud.MeasureEndsAtTheRoofEdge
open Catalog

def paragraph6 : List String := ["אמר", "רב", "נחמן", "מודה", "לי", "הונא", "היה", "מודד", "ובא", "וכלתה", "מדתו", "על", "שפת", "תקרה", "מותר", "לטלטל", "בכל", "הבית"]
def paragraph7 : List String := ["מאי", "טעמא", "הואיל", "ותקרת", "הבית", "חובטת"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayCarry (atRoofEdge byThrowing : Bool) : Bool := atRoofEdge || !byThrowing

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["אמר", "רב", "נחמן", "מודה"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 3 = ["מודה", "לי", "הונא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 9 = ["וכלתה", "מדתו", "על", "שפת", "תקרה", "מותר", "לטלטל", "בכל", "הבית"]) ∧
    (mayCarry true t = true ∧ mayCarry false false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 20).take 4 = ["הואיל", "ותקרת", "הבית", "חובטת"]) ∧
    (mayCarry false true = false ∧ mayCarry true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureEndsAtTheRoofEdge
