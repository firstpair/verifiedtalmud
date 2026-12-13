import VerifiedTalmud.Catalog
/-! 69a:5–8. CLARIFICATION Contrast the original literal inclusion of day three with the explicit clarification excluding it. -/
namespace Talmud.ExtendedCount
open Catalog

def ordinal (reporter teacher : Person) (includeThird : Bool) (n : Nat) :=
  reporter = «rav-yirmeyah-b-abba» ∧ teacher = «rav» ∧ 0 < n ∧ n ≤ 7 ∧ includeThird = false

def day (inclusive : Bool) (n : Nat) := if inclusive then n+2 else n+3

theorem difference (n : Nat) (h : ordinal «rav-yirmeyah-b-abba» «rav» false n) :
    day false n = day true n + 1 ∧ 4 ≤ day false n ∧ day false n ≤ 10 := by
  unfold ordinal at h; simp [day]; omega

theorem seventh (n : Nat) :
    (ordinal «rav-yirmeyah-b-abba» «rav» false n ∧ day false n = 7) ↔ n = 4 := by
  simp [ordinal,day]; omega

end Talmud.ExtendedCount
