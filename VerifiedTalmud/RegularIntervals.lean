import VerifiedTalmud.Catalog
/-! 10a:1–3. COMPARISON Count subsequent regular occurrences within the explicitly stated ranges. Keep the two histories separate. -/
namespace Talmud.RegularIntervals
open Catalog

def limited (r s : Person) (again : Bool) (n : Nat) :=
  r = «rav-giddel» ∧ s = «rav» ∧ 0 < n ∧ n ≤ (if again then 1 else 2)

theorem different (n : Nat) :
    (limited «rav-giddel» «rav» false n ∧ ¬limited «rav-giddel» «rav» true n) ↔ n = 2 := by
  simp [limited]
  omega

theorem shift (n : Nat) (h : n > 0) :
    limited «rav-giddel» «rav» false (n+1) ↔ limited «rav-giddel» «rav» true n := by
  simp [limited]
  omega

end Talmud.RegularIntervals
