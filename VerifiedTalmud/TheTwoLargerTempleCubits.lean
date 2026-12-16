import VerifiedTalmud.Catalog
/-! 98a:8. Use half-fingerbreadths and the preceding measurements on 98a. Gold and silver use the smaller excess over the standard cubit. For each cubit construction adds two half-fingerbreadths over the standard and metalwork adds one. Sum the increments alone. -/
namespace Talmud.TheTwoLargerTempleCubits
open Catalog

def words : List String := ["ותרתי", "למה", "לי", "חדא", "לכספא", "ודהבא", "וחדא", "לבניינא"]

abbrev metal147 (base : Nat) := base + 1
abbrev building147 (base : Nat) := base + 2

theorem textualCase (base : Nat) :
    ((words.drop 0).take 3 = ["ותרתי", "למה", "לי"] ∧
     (words.drop 3).take 3 = ["חדא", "לכספא", "ודהבא"]) ∧
    (base < metal147 base ∧ metal147 base + 1 = building147 base) := by
  refine ⟨by decide, ?_⟩
  unfold metal147 building147; omega

theorem consequence (n : Nat) :
    ((words.drop 3).take 5 = ["חדא", "לכספא", "ודהבא", "וחדא", "לבניינא"]) ∧
    (n * 2 - n = n ∧ (0 < n → n < n * 2)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheTwoLargerTempleCubits
