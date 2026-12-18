import VerifiedTalmud.Catalog
/-! 24a:10. For each of the two relationships, use the Gemara’s inference distinguishing the two procedures. Toggle the addition of these relationships to the warning rule. The drinking rule stays fixed. -/
namespace Talmud.WarningWithoutTheBitterWater
open Catalog

def words : List String := ["גמ׳", "מישתא", "הוא", "דלא", "שתייא", "הא", "קנוי", "מקני", "לה", "מה\"מ", "דת\"ר", "(במדבר", "ה,", "יב)", "דבר", "אל", "בני", "ישראל", "ואמרת", "לרבות", "ארוסה", "ושומרת", "יבם", "לקינוי"]

inductive Bond1295 where
  | betrothed | awaitingYavam
  deriving DecidableEq
open Bond1295
abbrev warned1295 (b : Bond1295) (extension : Bool) := match b with
  | betrothed | awaitingYavam => extension
abbrev drinks1295 (_ : Bond1295) := false

theorem textualCase (b : Bond1295) :
    ((words.drop 1).take 8 = ["מישתא", "הוא", "דלא", "שתייא", "הא", "קנוי", "מקני", "לה"]) ∧
    (warned1295 b true = true ∧ drinks1295 b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bond1295) (e : Bool) :
    ((words.drop 18).take 6 = ["ואמרת", "לרבות", "ארוסה", "ושומרת", "יבם", "לקינוי"]) ∧
    ((warned1295 b e ≠ drinks1295 b) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.WarningWithoutTheBitterWater
