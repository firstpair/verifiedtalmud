import VerifiedTalmud.Catalog
/-! 12a:1. The water is unwanted. With no use for the collected liquid, incidental protection alone does not establish purposeful collection. The pouch normally provides evidence of discharge. The objection relies on that ordinary use precisely when there is no present need. -/
namespace Talmud.TheWallAndTheReceivingPouch
open Catalog

def words : List String := ["שלא", "ילקה", "הכותל", "אינו", "בכי", "יותן", "מי", "דמי", "התם", "לא", "קא", "בעי", "להו", "להני", "משקין", "כלל", "הכא", "קא", "בעי", "להו", "להאי", "כיס", "לקבולי", "ביה", "זיבה"]

abbrev use831 (wantedNow usualPurpose : Bool) := wantedNow || usualPurpose

theorem textualCase (n u : Bool) :
    ((words.drop 0).take 6 = ["שלא", "ילקה", "הכותל", "אינו", "בכי", "יותן"] ∧
     (words.drop 8).take 8 = ["התם", "לא", "קא", "בעי", "להו", "להני", "משקין", "כלל"]) ∧
    (use831 n u = false ↔ n = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases u <;> decide

theorem consequence (n : Bool) :
    ((words.drop 16).take 9 = ["הכא", "קא", "בעי", "להו", "להאי", "כיס", "לקבולי", "ביה", "זיבה"]) ∧
    (use831 n true ≠ use831 n false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheWallAndTheReceivingPouch
