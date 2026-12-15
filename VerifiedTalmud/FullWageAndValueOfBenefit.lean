import VerifiedTalmud.Catalog
/-! 111a:1. The hirer who undertook payment owes the worker the full wage. The first transfer is wages and the second reimbursement. The field owner repays the benefit received. When it is smaller than the wage, the hirer bears a positive difference. -/
namespace Talmud.FullWageAndValueOfBenefit
open Catalog

def words : List String := ["וזה", "לפי", "שאין", "פעולתו", "אצלו", "היכי", "דמי", "אי", "דאמר", "להו", "שכרכם", "עלי", "שכרו", "עליו", "הוא", "דתניא", "השוכר", "את", "הפועל", "לעשות", "בשלו", "והראהו", "בשל", "חבירו", "נותן", "לו", "שכרו", "משלם", "וחוזר", "ונוטל", "מבעל", "הבית", "מה", "שההנה", "אותו"]

abbrev transfers (wage benefit : Nat) := (wage,benefit)
abbrev netCost (wage benefit : Nat) := wage - benefit

theorem textualCase (w b : Nat) :
    ((words.drop 10).take 2 = ["שכרכם", "עלי"] ∧
     (words.drop 24).take 4 = ["נותן", "לו", "שכרו", "משלם"]) ∧
    ((transfers w b).1 = w ∧ (transfers w b).2 = b) := by
  refine ⟨by decide, ?_⟩
  constructor <;> rfl

theorem consequence (w b : Nat) :
    ((words.drop 28).take 7 = ["וחוזר", "ונוטל", "מבעל", "הבית", "מה", "שההנה", "אותו"]) ∧
    (b < w → netCost w b > 0 ∧ netCost w b + b = w) := by
  refine ⟨by decide, ?_⟩
  unfold netCost; omega

end Talmud.FullWageAndValueOfBenefit
