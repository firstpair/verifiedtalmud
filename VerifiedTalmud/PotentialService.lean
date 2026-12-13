import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 76b:5-7. Rabbi Shimon’s distinction is read as readiness before the overnight lapse rather than completed service.
MODEL: Compare distinct ordered slots and assume actual performance cannot precede readiness.
-/
namespace Talmud.PotentialService
open Catalog

def test (v : Person) (ready deadline : Nat) := v=«shimon-bar-yochai» ∧ ready<deadline

theorem difference (r p d : Nat) :
    (test «shimon-bar-yochai» r d ∧ ¬test «shimon-bar-yochai» p d) ↔ r<d ∧ d≤p := by
  simp [test] at * <;> omega

theorem sufficient (r p d : Nat) (h : r≤p) (k : test «shimon-bar-yochai» p d) :
    test «shimon-bar-yochai» r d ∧ p-r<d-r := by
  simp [test] at * <;> omega

end Talmud.PotentialService
