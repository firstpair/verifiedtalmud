import VerifiedTalmud.Catalog
/-! 7b:9. Cases 0–4 are the mishna’s list: a sandal fetus, a placenta, a formed sac, a fetus that emerged in pieces, and a maidservant who miscarried; any other number is a case outside this list. In each listed case the woman brings an offering and it is eaten. The mishna adds the maidservant who miscarried as the fifth case; the list has exactly five. -/
namespace Talmud.MiscarriagesThatBringAnEatenOffering
open Catalog

def words : List String := ["המפלת", "סנדל", "או", "שיליא", "או", "שפיר", "מרוקם", "והיוצא", "מחותך", "וכן", "שפחה", "שהפילה", "מביאה", "קרבן", "ונאכל"]

abbrev bringsEatenOffering (caseNo : Nat) : Bool := decide (caseNo < 5)

theorem textualCase  :
    ((words.drop 0).take 7 = ["המפלת", "סנדל", "או", "שיליא", "או", "שפיר", "מרוקם"]) ∧
    (bringsEatenOffering 0 = true ∧ bringsEatenOffering 1 = true ∧ bringsEatenOffering 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["וכן", "שפחה", "שהפילה", "מביאה", "קרבן", "ונאכל"]) ∧
    (bringsEatenOffering 4 = true ∧ bringsEatenOffering 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiscarriagesThatBringAnEatenOffering
