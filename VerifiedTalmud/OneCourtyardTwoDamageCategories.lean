import VerifiedTalmud.Catalog
/-! 14a:26. Use true for eating and false for horn. Private here means the injured party’s courtyard. For horn the site counts as public. Switching categories reverses the classification in this case. -/
namespace Talmud.OneCourtyardTwoDamageCategories
open Catalog

def words : List String := ["דלגבי", "שן", "הויא", "לה", "חצר", "הניזק", "לגבי", "קרן", "הויא", "לה", "רשות", "הרבים"]

abbrev private114 (eating : Bool) := eating
abbrev public114 (eating : Bool) := !eating

theorem textualCase  :
    ((words.drop 0).take 6 = ["דלגבי", "שן", "הויא", "לה", "חצר", "הניזק"]) ∧
    (private114 true = true ∧ public114 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 6).take 6 = ["לגבי", "קרן", "הויא", "לה", "רשות", "הרבים"]) ∧
    (private114 (!e) = public114 e ∧ private114 (!e) ≠ private114 e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OneCourtyardTwoDamageCategories
