import VerifiedTalmud.Catalog
/-! 80b:5. With no separate exchange of services, paid custody ends at that declaration. For the two private arrangements the return service counts as compensation. -/
namespace Talmud.ArtisanAndReciprocalSafekeeping
open Catalog

def words : List String := ["מתני׳", "כל", "האומנין", "שומרי", "שכר", "הן", "וכולן", "שאמרו", "טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם", "שמור", "לי", "ואשמור", "לך", "שומר", "שכר", "שמור", "לי", "וא\"ל", "הנח", "לפני", "שומר", "חנם"]

abbrev paid518 (artisan collect reciprocal : Bool) := (artisan && !collect) || reciprocal

theorem textualCase (c : Bool) :
    ((words.drop 1).take 5 = ["כל", "האומנין", "שומרי", "שכר", "הן"] ∧
     (words.drop 8).take 7 = ["טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם"]) ∧
    (paid518 true c false = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    ((words.drop 15).take 6 = ["שמור", "לי", "ואשמור", "לך", "שומר", "שכר"] ∧
     (words.drop 21).take 7 = ["שמור", "לי", "וא\"ל", "הנח", "לפני", "שומר", "חנם"]) ∧
    (paid518 false false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ArtisanAndReciprocalSafekeeping
