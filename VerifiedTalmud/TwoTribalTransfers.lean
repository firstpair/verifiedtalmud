import VerifiedTalmud.Catalog
/-! 112b:3. The two verses are assigned distinct routes of inheritance. A true flag denotes a transfer through the husband. -/
namespace Talmud.TwoTribalTransfers
open Catalog

def words : List String := ["אתה", "אומר", "בסבת", "הבן", "או", "אינו", "אלא", "בסבת", "הבעל", "כשהוא", "אומר", "(במדבר", "לו,", "ט)", "ולא", "תסוב", "נחלה", "ממטה", "למטה", "אחר", "הרי", "בסבת", "הבעל", "אמור", "הא", "מה", "אני", "מקיים", "ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה", "בסבת", "הבן", "הכתוב", "מדבר"]

def separateRoutes (seven nine : Bool) := seven != nine

theorem deduction (a b : Bool) (h : separateRoutes a b = true) (hb : b = true) :
    ((words.drop 20).take 4 = ["הרי", "בסבת", "הבעל", "אמור"] ∧
     (words.drop 36).take 4 = ["בסבת", "הבן", "הכתוב", "מדבר"]) ∧
    (a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp_all [separateRoutes]

theorem ambiguity  :
    ((words.drop 0).take 9 = ["אתה", "אומר", "בסבת", "הבן", "או", "אינו", "אלא", "בסבת", "הבעל"]) ∧
    (separateRoutes true false = true ∧ separateRoutes false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTribalTransfers
