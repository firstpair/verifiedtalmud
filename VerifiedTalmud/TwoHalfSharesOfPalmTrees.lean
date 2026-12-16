import VerifiedTalmud.Catalog
/-! 109b:13. The father’s bequest names one palm tree. The holdings are two half interests in separate trees. In units of half a tree the amounts coincide. For nonnegative whole and half interests there are exactly two possibilities. Equality by quantity leaves open whether ordinary speech treats divided interests as a tree. -/
namespace Talmud.TwoHalfSharesOfPalmTrees
open Catalog

def words : List String := ["ההוא", "דאמר", "להו", "דיקלא", "לברת", "שכיב", "ושביק", "תרי", "פלגי", "דדיקלא"]

abbrev halves174 (whole half : Nat) := 2*whole + half

theorem textualCase  :
    ((words.drop 3).take 2 = ["דיקלא", "לברת"] ∧
     (words.drop 7).take 3 = ["תרי", "פלגי", "דדיקלא"]) ∧
    (halves174 0 2 = halves174 1 0 ∧ (0:Nat) ≠ 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w h : Nat) :
    ((words.drop 6).take 4 = ["ושביק", "תרי", "פלגי", "דדיקלא"]) ∧
    (halves174 w h = 2 ↔ (w = 1 ∧ h = 0) ∨ (w = 0 ∧ h = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold halves174
  omega

end Talmud.TwoHalfSharesOfPalmTrees
