import VerifiedTalmud.Catalog
/-! 52b:9. The flag says the other refused to take back the coin; he has only a grievance. The flag says the other is pious; another person cannot be compelled to take the coin back. -/
namespace Talmud.ErodedCoinOnlyAGrievance
open Catalog

def words : List String := ["ה\"ק", "הא", "אחר", "אע\"פ", "שאין", "מקבלה", "הימנו", "אין", "לו", "עליו", "אלא", "תרעומת:"]

abbrev mayCompel (pious : Bool) : Bool := false
abbrev hasGrievance (refused : Bool) : Bool := refused

theorem textualCase (a : Bool) :
    ((words.drop 7).take 4 = ["אין", "לו", "עליו", "אלא"]) ∧
    (hasGrievance a = a ∧ mayCompel a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 1).take 6 = ["הא", "אחר", "אע\"פ", "שאין", "מקבלה", "הימנו"]) ∧
    (mayCompel a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ErodedCoinOnlyAGrievance
