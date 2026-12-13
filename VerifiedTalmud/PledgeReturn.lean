import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:13:2. Meir excludes both kinds of widow. Judah allows taking a pledge from the wealthy widow without returning it.
MODEL: Test an entire plan on indexed accounts. The repeated return at issue is not final release.
-/
namespace Talmud.PledgeReturn
open Catalog

def permits (v : Person) (poor take visit : Nat → Prop) :=
  ∀ i, take i → v = «rabbi-yehudah-b-ilai» ∧ ¬ poor i ∧ ¬ visit i

theorem divergence (p t r : Nat → Prop) :
    (permits «rabbi-yehudah-b-ilai» p t r ∧ ¬ permits «rabbi-meir» p t r) ↔
    (∃ i, t i) ∧ ∀ i, t i → ¬(p i ∨ r i) := by
  simp [permits, «rabbi-yehudah-b-ilai», «rabbi-meir», not_or]; grind

theorem routineReturns (p t r : Nat → Prop) (h : ∀ i, t i → r i) :
    permits «rabbi-yehudah-b-ilai» p t r ↔ permits «rabbi-meir» p t r := by
  simp [permits, «rabbi-yehudah-b-ilai», «rabbi-meir»]; grind

end Talmud.PledgeReturn
