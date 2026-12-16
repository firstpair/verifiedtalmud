import VerifiedTalmud.Catalog
/-! 33a:15–17. Normalize the principal to one unit. The repeated appeal to principal explains why none of these examples isolates liability for a fine alone. Each multiple includes the full principal. The subsequent example appeals to humiliation and loss of value separately and is outside the arithmetic. -/
namespace Talmud.WhyTheMultiplesDoNotIsolateTheFine
open Catalog

def paragraph15 : List String := ["ת\"ש", "תשלומי", "כפל", "משום", "קרנא"]
def paragraph16 : List String := ["ותשלומי", "ד'", "וה'", "משום", "קרנא"]
def paragraph17 : List String := ["שאנס", "איש", "פלוני", "ופתה", "את", "בתי", "משום", "בושת", "ופגם"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev components104 (principal : Nat) := [principal + principal, principal + 3 * principal, principal + 4 * principal]

theorem textualCase  :
    ((words.drop 1).take 4 = ["תשלומי", "כפל", "משום", "קרנא"] ∧
     (words.drop 5).take 5 = ["ותשלומי", "ד'", "וה'", "משום", "קרנא"]) ∧
    (components104 1 = [2,4,5]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p t : Nat) :
    ((words.drop 3).take 2 = ["משום", "קרנא"] ∧
     (words.drop 8).take 2 = ["משום", "קרנא"] ∧
     (words.drop 16).take 3 = ["משום", "בושת", "ופגם"]) ∧
    (0 < p → t ∈ components104 p → p ≤ t ∧ 0 < t) := by
  refine ⟨by decide, ?_⟩
  simp [components104]; omega

end Talmud.WhyTheMultiplesDoNotIsolateTheFine
