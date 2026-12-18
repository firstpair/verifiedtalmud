import VerifiedTalmud.Catalog
/-! 40a:11. Five. The flag says whether its hip is dislocated. -/
namespace Talmud.LegsAndHipsMayBeSlaughtered
open Catalog

def words : List String := ["מתני׳", "בעל", "חמש", "רגלים", "או", "שאין", "לו", "אלא", "שלש", "ושרגליו", "שהוא", "קלוטות", "כשל", "חמור", "והשחול", "והכסול", "איזהו", "שחול", "שנשמטה", "יריכו", "וכסול", "שאחת", "מיריכים", "גבוהות:"]

abbrev listed2497 : List String := ["five legs","three legs","closed hooves","shaḥul","kasul"]
abbrev shahul2497 (hipDislocated : Bool) : Bool := hipDislocated

theorem textualCase  :
    ((words.drop 1).take 15 = ["בעל", "חמש", "רגלים", "או", "שאין", "לו", "אלא", "שלש", "ושרגליו", "שהוא", "קלוטות", "כשל", "חמור", "והשחול", "והכסול"]) ∧
    (listed2497.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["איזהו", "שחול", "שנשמטה", "יריכו"]) ∧
    (shahul2497 true = true ∧ shahul2497 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LegsAndHipsMayBeSlaughtered
