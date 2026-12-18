import VerifiedTalmud.Catalog
/-! 44b:10. Food 0 spleen, 1 leeks; organ 0 intestines, 1 teeth. The reverse. -/
namespace Talmud.SpleenAndLeeks
open Catalog

def words : List String := ["ת\"ר", "טחול", "יפה", "לשינים", "וקשה", "לבני", "מעים", "כרישין", "קשין", "לשינים", "ויפין", "לבני", "מעים", "כל", "ירק", "חי", "מוריק", "וכל", "קטן", "מקטין", "וכל", "נפש", "משיב", "את", "הנפש", "וכל", "קרוב", "לנפש", "משיב", "את", "הנפש", "כרוב", "למזון", "ותרדין", "לרפואה", "אוי", "לו", "לבית", "שהלפת", "עוברת", "בתוכו:"]

abbrev good2500 (food organ : Nat) : Bool := food != organ

theorem textualCase  :
    ((words.drop 1).take 6 = ["טחול", "יפה", "לשינים", "וקשה", "לבני", "מעים"]) ∧
    (good2500 0 1 = true ∧ good2500 0 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["כרישין", "קשין", "לשינים", "ויפין", "לבני", "מעים"]) ∧
    (good2500 1 0 = true ∧ good2500 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpleenAndLeeks
