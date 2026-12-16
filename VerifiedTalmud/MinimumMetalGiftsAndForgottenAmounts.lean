import VerifiedTalmud.Catalog
/-! 106b:16. Gold and silver use dinars of their respective metals. Copper is valued in a silver maa. Keep the denominations distinct. In one fixed unit assume all amounts through an upper bound remain possible. If the minimum is below that bound, it leaves at least one possible pledge uncovered. -/
namespace Talmud.MinimumMetalGiftsAndForgottenAmounts
open Catalog

def words : List String := ["הרי", "עלי", "זהב", "לא", "יפחות", "מדינר", "זהב", "כסף", "לא", "יפחות", "מדינר", "כסף", "נחשת", "לא", "יפחות", "ממעה", "כסף", "פירשתי", "ואיני", "יודע", "מה", "פירשתי", "יהא", "מביא", "עד", "שיאמר", "לא", "לכך", "נתכוונתי:"]

abbrev minima148 := [(words.drop 5).take 2, (words.drop 10).take 2, (words.drop 15).take 2]

theorem textualCase  :
    ((words.drop 2).take 5 = ["זהב", "לא", "יפחות", "מדינר", "זהב"] ∧
     (words.drop 7).take 5 = ["כסף", "לא", "יפחות", "מדינר", "כסף"] ∧
     (words.drop 12).take 5 = ["נחשת", "לא", "יפחות", "ממעה", "כסף"]) ∧
    (minima148 = [["מדינר","זהב"],["מדינר","כסף"],["ממעה","כסף"]]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m bound : Nat) :
    ((words.drop 17).take 5 = ["פירשתי", "ואיני", "יודע", "מה", "פירשתי"] ∧
     (words.drop 24).take 5 = ["עד", "שיאמר", "לא", "לכך", "נתכוונתי:"]) ∧
    (m < bound → ∃ pledge : Nat, m < pledge ∧ pledge ≤ bound) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨bound,h, Nat.le_refl _⟩

end Talmud.MinimumMetalGiftsAndForgottenAmounts
