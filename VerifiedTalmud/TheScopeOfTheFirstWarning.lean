import VerifiedTalmud.Catalog
import VerifiedTalmud.PrayingMaidenLikeYohani
/-! 22a:8. Restrict attention to the first item. Compare the initial broad reading with 22a:11 where prayer conceals misconduct. The preceding counterexample on 22a:9 motivates that restriction. The imported test addresses only the first type. A widow outside that type cannot be classified by this test, irrespective of the second flag. -/
namespace Talmud.TheScopeOfTheFirstWarning
open Catalog

def words : List String := ["אשה", "פרושה", "וכו'", "ת\"ר", "בתולה", "צליינית", "ואלמנה", "שובבית", "וקטן", "שלא", "כלו", "לו", "חדשיו", "הרי", "אלו", "מבלי", "עולם"]

abbrev narrowed1739 := Talmud.PrayingMaidenLikeYohani.erodesWorld

theorem textualCase (m c : Bool) :
    ((words.drop 4).take 2 = ["בתולה", "צליינית"] ∧
     (words.drop 13).take 4 = ["הרי", "אלו", "מבלי", "עולם"]) ∧
    (narrowed1739 m c ≠ m ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 4).take 4 = ["בתולה", "צליינית", "ואלמנה", "שובבית"]) ∧
    (narrowed1739 false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheScopeOfTheFirstWarning
