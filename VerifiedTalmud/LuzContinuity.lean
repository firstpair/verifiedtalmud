import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 46b:11. Luz is said to have escaped both population displacement by Sennacherib and destruction by Nebuchadnezzar.
MODEL: Test a two-stage account of continuity. The city needs both an undispersed community and an undestroyed site to preserve both features. Neither safeguard implies the other, and the account is not historical verification.
-/
namespace Talmud.LuzContinuity
open Catalog

def test (v w : Person) (p d c s : Prop) := v=«sennacherib» ∧ w=«nebuchadnezzar» ∧ ( (¬p → c) ∧ (¬d → s))

theorem criterion (p d c s : Prop) (h : test «sennacherib» «nebuchadnezzar» p d c s) (q : ¬(c ∧ s)) :
    p ∨ d := by
  simp [test,«sennacherib»,«nebuchadnezzar»] at * <;> grind

theorem boundary (p d c s : Prop) (h : test «sennacherib» «nebuchadnezzar» p d c s) (q : ¬p) (r : ¬s) :
    c ∧ d ∧ ¬test «sennacherib» «nebuchadnezzar» p False c s := by
  simp [test,«sennacherib»,«nebuchadnezzar»] at * <;> grind

end Talmud.LuzContinuity
