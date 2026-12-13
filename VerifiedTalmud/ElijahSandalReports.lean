import VerifiedTalmud.Catalog
/-! 32a:5–6. The second report reverses the proposed shoe ruling. A false response flag for an unmentioned case means no assent is recorded. Only the sandal has an explicit refusal in both versions. For a shoe the second version accepts a prohibition. -/
namespace Talmud.ElijahSandalReports
open Catalog

def paragraph5 : List String := ["דאמר", "רבה", "אמר", "רב", "כהנא", "אמר", "רב", "אם", "יבא", "אליהו", "ויאמר", "חולצין", "במנעל", "שומעין", "לו", "אין", "חולצין", "בסנדל", "אין", "שומעין", "לו", "שכבר", "נהגו", "העם", "בסנדל"]
def paragraph6 : List String := ["ורב", "יוסף", "אמר", "רב", "כהנא", "אמר", "רב", "אם", "יבא", "אליהו", "ויאמר", "אין", "חולצין", "במנעל", "שומעין", "לו", "אין", "חולצין", "בסנדל", "אין", "שומעין", "לו", "שכבר", "נהגו", "העם", "בסנדל"]

def words : List String := paragraph5 ++ paragraph6
abbrev response (second sandal permit : Bool) := sandal = false ∧ permit ≠ second

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 9).take 1 = ["אליהו"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 1 = ["יוסף"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["חולצין", "במנעל", "שומעין", "לו"] ∧
     (words.drop 36).take 5 = ["אין", "חולצין", "במנעל", "שומעין", "לו"]) ∧
    (response s false p ↔ p = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (sandal : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 6 = ["אין", "חולצין", "בסנדל", "אין", "שומעין", "לו"] ∧
     (words.drop 21).take 4 = ["שכבר", "נהגו", "העם", "בסנדל"]) ∧
    ((¬ response false sandal false ∧ ¬ response true sandal false) ↔ sandal = true) := by
  refine ⟨by decide, ?_⟩
  cases sandal <;> decide

end Talmud.ElijahSandalReports
