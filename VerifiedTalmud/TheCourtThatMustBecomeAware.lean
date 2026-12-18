import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoMinoritiesUnderTwoCourts
/-! 3b:1. Assume the congregation brings the offering and two disjoint minorities of three among ten. The earlier court cannot acquire awareness. The switch selects the proposed requirement, which remains unresolved. Keep all other conditions fixed as satisfied and vary the group sizes. The two rules disagree only above half and without the requisite awareness. -/
namespace Talmud.TheCourtThatMustBecomeAware
open Catalog

def words : List String := ["או", "דלמא", "[ידיעה]", "דההוא", "ב\"ד", "דהורו", "בעינן", "תיקו"]

abbrev combined1660 := Talmud.TwoMinoritiesUnderTwoCourts.majority
abbrev liable1660 (same aware : Bool) (a b n : Nat) := combined1660 a b n && (!same || aware)

theorem textualCase (s : Bool) :
    ((words.drop 3).take 5 = ["דההוא", "ב\"ד", "דהורו", "בעינן", "תיקו"]) ∧
    (liable1660 s false 3 3 10 = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) (a b n : Nat) :
    ((words.drop 0).take 7 = ["או", "דלמא", "[ידיעה]", "דההוא", "ב\"ד", "דהורו", "בעינן"]) ∧
    (liable1660 false w a b n ≠ liable1660 true w a b n ↔ n < 2*(a+b) ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [liable1660, combined1660, Talmud.TwoMinoritiesUnderTwoCourts.majority]

end Talmud.TheCourtThatMustBecomeAware
