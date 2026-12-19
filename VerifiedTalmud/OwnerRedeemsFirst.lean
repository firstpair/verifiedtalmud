import VerifiedTalmud.Catalog
/-! 13a:7. The owner first. Sold. -/
namespace Talmud.OwnerRedeemsFirst
open Catalog

def words : List String := ["מצות", "הגאולה", "באדון", "הוא", "קודם", "לכל", "אדם", "שנאמר", "(ויקרא", "כז,", "כז)", "ואם", "לא", "יגאל", "ונמכר", "בערכך:"]

abbrev ownerFirst4299 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מצות", "הגאולה", "באדון", "הוא", "קודם", "לכל", "אדם"]) ∧
    (ownerFirst4299 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ואם", "לא", "יגאל", "ונמכר", "בערכך:"]) ∧
    (ownerFirst4299 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnerRedeemsFirst
