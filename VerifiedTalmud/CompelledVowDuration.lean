import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 28a:6-8. Rav’s conditional formulation is reconciled with an unspoken limit to today under compulsion.
MODEL: Assume the triggering condition holds and no spoken limit. Track the exception for a specific intention amid coercion separately from ordinary speech.
-/
namespace Talmud.CompelledVowDuration
open Catalog

def test (v : Person) (c i : Prop) (d : Nat) := v=«rav» ∧ ((d=0 ∨ ¬(c ∧ i)))

theorem criterion (i : Prop) (d : Nat) :
    test «rav» False i d ∧ ¬test «rav» True i d ↔ i ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (c i : Prop) (d t : Nat) (h : ¬test «rav» c i d) (q : d≤t) :
    ¬test «rav» c i t ∧ test «rav» c False t := by
  simp [test] at * <;> grind

end Talmud.CompelledVowDuration
