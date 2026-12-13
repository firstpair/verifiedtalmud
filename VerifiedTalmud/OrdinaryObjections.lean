import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 72b:8-13. Rav Pappa and Rav Ashi differ on an express condition against outstanding vows.
MODEL: Count ordinary concerns separately from unusual ones, without extending this comparison to unconditional marriage.
-/
namespace Talmud.OrdinaryObjections
open Catalog

def test (v : Person) (common rare : Nat) := 0<common ∨ (v=«rav-pappa» ∧ 0<rare)

theorem split (c r : Nat) :
    (test «rav-pappa» c r ∧ ¬test «rav-ashi» c r) ↔ c=0 ∧ 0<r := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> omega

theorem remove (c r k : Nat) (h : 0<r) :
    (test «rav-pappa» (c-k) r ∧ ¬test «rav-ashi» (c-k) r) ↔ c≤k := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> omega

end Talmud.OrdinaryObjections
