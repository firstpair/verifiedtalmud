import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:2:18. Rabbi Shimon counts himself and his son in both hypothetical groups.
MODEL: Use the Aramaic תלתין as thirty although the English reads three. Count other members besides the named pair. Neither total is asserted as fact.
-/
namespace Talmud.NamedPairRemainder
open Catalog

def test (v : Person) (n r : Nat) := v=«shimon-bar-yochai» ∧ ((n=30 ∨ n=2) ∧ n=2+r)

theorem criterion (n r : Nat) (p : test «shimon-bar-yochai» n r) :
    r=0 ∨ r=28 := by
  simp [test] at * <;> grind

theorem boundary (n r : Nat) (p : test «shimon-bar-yochai» n r) :
    (r<2 ↔ n=2) ∧ (r>2 ↔ n=30) := by
  simp [test] at * <;> grind

end Talmud.NamedPairRemainder
