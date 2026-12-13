import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 29a:8-9. The accounts naming Nebuzaradan cite the seventh and tenth, reconciled by distinguishing entry from later events.
MODEL: Model the intervening calendar dates only. Do not assign a further event to a day based solely on the gap.
-/
namespace Talmud.TwoDestructionDates
open Catalog

def test (v : Person) (d : Nat) := v=«nebuzaradan» ∧ (7<d ∧ d<10)

theorem criterion (d : Nat) :
    test «nebuzaradan» d ∧ ¬test «nebuzaradan» (d+1) ↔ d=9 := by
  simp [test] at * <;> grind

theorem boundary (d e : Nat) (q : test «nebuzaradan» d) (h : test «nebuzaradan» e) (k : d<e) :
    d=8 ∧ e=9 := by
  simp [test] at * <;> grind

end Talmud.TwoDestructionDates
