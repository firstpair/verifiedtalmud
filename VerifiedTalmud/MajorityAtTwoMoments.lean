import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 3a:14-16. The discussion rejects awareness alone for Rabbi Shimon and requires liability at both moments.
MODEL: Treat majority as strict at offense and awareness in congregations whose sizes can change.
-/
namespace Talmud.MajorityAtTwoMoments
open Catalog

def test (v : Person) (a x b y : Nat) := v=«shimon-bar-yochai» ∧ (a<x ∧ b<y)

theorem criterion (a x b y : Nat) :
    a<x ∧ ¬test «shimon-bar-yochai» a x b y ↔ a<x ∧ y≤b := by
  simp [test] at * <;> grind

theorem boundary (a x b y : Nat) (h : a<x) (k : y≤b) (n : Nat) :
    test «shimon-bar-yochai» a x b (y+n) ↔ b-y<n := by
  simp [test] at * <;> grind

end Talmud.MajorityAtTwoMoments
