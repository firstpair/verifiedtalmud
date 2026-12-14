import VerifiedTalmud.Catalog
/-! 73b:11–12. The flag records that a man knows betrothal with less than a peruta does not take effect. Let v be the value given and p the value of a peruta in one unit. -/
namespace Talmud.BetrothalBelowPeruta
open Catalog

def paragraph11 : List String := ["לא", "טעות", "פחות", "משוה", "פרוטה", "פחות", "משוה", "פרוטה", "בהדיא", "קתני", "לה", "קידשה", "בטעות", "ופחות", "משוה", "פרוטה", "פרושי", "קא", "מפרש", "קידשה", "בטעות", "כיצד", "כגון", "שקידשה", "בפחות", "משוה", "פרוטה"]
def paragraph12 : List String := ["במאי", "קא", "מיפלגי", "מר", "סבר", "אדם", "יודע", "שאין", "קדושין", "תופסין", "בפחות", "משוה", "פרוטה", "וגמר", "ובעל", "לשם", "קדושין", "ומר", "סבר", "אין", "אדם", "יודע", "שאין", "קדושין", "תופסין", "בפחות", "משוה", "פרוטה", "וכי", "קא", "בעל", "אדעתא", "דקדושין", "הראשונים", "בעל"]

def words : List String := paragraph11 ++ paragraph12
abbrev laterActBetroths (knowsInvalid : Bool) := knowsInvalid

theorem textualCase (k : Bool) :
    ((words.drop 32).take 12 = ["אדם", "יודע", "שאין", "קדושין", "תופסין", "בפחות", "משוה", "פרוטה", "וגמר", "ובעל", "לשם", "קדושין"]) ∧
    (laterActBetroths k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (v p : Nat) :
    ((words.drop 22).take 5 = ["כגון", "שקידשה", "בפחות", "משוה", "פרוטה"]) ∧
    (v < p → ¬ p ≤ v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetrothalBelowPeruta
