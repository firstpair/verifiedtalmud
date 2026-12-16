import VerifiedTalmud.Catalog
/-! 68b:14. The question about the earlier position is answered by the four words invoking a presumption of continuing flow. Model only the initial objection to relying on the first day. The later acceptance of a clear check differs precisely when the objection blocks a clear result. -/
namespace Talmud.TheInitialOpenSpringPresumption
open Catalog

def words : List String := ["ומעיקרא", "מאי", "סבר", "הואיל", "והוחזק", "מעין", "פתוח"]

abbrev initial193 (openSpring clearCheck : Bool) := clearCheck && !openSpring

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומעיקרא", "מאי", "סבר"] ∧
     (words.drop 3).take 4 = ["הואיל", "והוחזק", "מעין", "פתוח"]) ∧
    (words.drop 3 = ["הואיל","והוחזק","מעין","פתוח"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o c : Bool) :
    ((words.drop 4).take 3 = ["והוחזק", "מעין", "פתוח"]) ∧
    (initial193 o c ≠ c ↔ o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.TheInitialOpenSpringPresumption
