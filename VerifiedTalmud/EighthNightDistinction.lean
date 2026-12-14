import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 12a:14-15. The contradiction raised by Rabbi Appetoriki is resolved by distinguishing consecration from acceptance.
MODEL: Use ordered instants for nightfall and following daylight with no independent defects.
-/
namespace Talmud.EighthNightDistinction
open Catalog

def test (a : Prop) (n d t : Nat) := n<d ∧ ((a ∧ d≤t) ∨ (¬a ∧ n≤t))

theorem criterion (n d t : Nat) :
    test False n d t ∧ ¬test True n d t ↔ n≤t ∧ t<d := by
  simp [test] at * <;> grind

theorem boundary (n d t x : Nat) (q : test False n d t) :
    test True n d (t+x) ↔ d-t≤x := by
  simp [test] at * <;> grind

end Talmud.EighthNightDistinction
