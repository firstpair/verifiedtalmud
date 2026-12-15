import VerifiedTalmud.Catalog
/-! 82a:11. Count the later acts completing a prohibited pairing in each order using the Mishnah’s nominal forty per act. Compare the reported totals while keeping the two family structures distinct. -/
namespace Talmud.CountingLaterActsInTwoOrders
open Catalog

def words : List String := ["מתני׳", "שחט", "פרה", "ואח\"כ", "שני", "בניה", "סופג", "שמונים", "שחט", "שני", "בניה", "ואחר", "כך", "שחטה", "סופג", "את", "הארבעים", "שחטה", "ואת", "בתה", "ואת", "בת", "בתה", "סופג", "שמונים"]

abbrev laterActs (motherFirst : Bool) := if motherFirst then 2 else 1
abbrev statedCount (motherFirst : Bool) := 40 * laterActs motherFirst

theorem textualCase  :
    ((words.drop 1).take 7 = ["שחט", "פרה", "ואח\"כ", "שני", "בניה", "סופג", "שמונים"] ∧
     (words.drop 8).take 9 = ["שחט", "שני", "בניה", "ואחר", "כך", "שחטה", "סופג", "את", "הארבעים"]) ∧
    (statedCount true = 2 * statedCount false ∧ statedCount false = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 17).take 8 = ["שחטה", "ואת", "בתה", "ואת", "בת", "בתה", "סופג", "שמונים"]) ∧
    (statedCount m = 80 ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CountingLaterActsInTwoOrders
