import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:7:6. Rabbi Shimon is aligned with the Rabbis, who classify ten trees per bet seah as closely planted. Eliezer ben Jacob treats them as sparse.
MODEL: Apply the holiday irrigation analogy only to uniform planting in equal plots, interpolating monotonically. Exclude mere drawing between trees.
-/
namespace Talmud.OrchardContinuity
open Catalog

def test (v : Person) (trees plots : Nat) := v=«shimon-bar-yochai» ∧ 0<plots ∧ 10*plots≤trees
def strict (trees plots : Nat) := 0<plots ∧ 10*plots<trees

theorem middle (t p : Nat) :
    (test «shimon-bar-yochai» t p ∧ ¬strict t p) ↔ 0<p ∧ t=10*p := by
  simp [test,strict] at * <;> omega

theorem joining (a b p q : Nat) (h : test «shimon-bar-yochai» a p) (k : test «shimon-bar-yochai» b q) :
    strict (a+b) (p+q) ↔ strict a p ∨ strict b q := by
  simp [test,strict] at * <;> omega

end Talmud.OrchardContinuity
