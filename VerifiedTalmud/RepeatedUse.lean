import VerifiedTalmud.Catalog

namespace Talmud.RepeatedUse
open Catalog
set_option autoImplicit false

/- Count otherwise qualifying successive uses, all of one item.
   The two classes in dispute are represented by a vessel flag. -/
def tally (p : Person) (_vessel : Bool) (n : Nat) :=
  if p = «rabbi-nehemiyah» then n else 0

def initialView (vessel : Bool) (n : Nat) := if vessel then min n 1 else n

theorem separation (v : Bool) (n : Nat) :
    initialView v n < tally «rabbi-nehemiyah» v n ↔ v = true ∧ 2 ≤ n := by
  cases v <;> simp [initialView,tally] <;> omega

theorem two_blocks (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    tally «rabbi-nehemiyah» true (m+n) =
      tally «rabbi-nehemiyah» true m + tally «rabbi-nehemiyah» true n ∧
    initialView true (m+n) + 1 = initialView true m + initialView true n := by
  simp [initialView,tally]
  omega

theorem ambiguous_first :
    ∀ v, initialView v 1 = tally «rabbi-nehemiyah» v 1 := by
  intro v
  cases v <;> simp [initialView,tally]

end Talmud.RepeatedUse
