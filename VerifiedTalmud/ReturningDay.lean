import VerifiedTalmud.Catalog
/-! 110b:6–7. Compare Akiva’s and Eliezer’s readings of the day image with Shimon’s conditional reading, restricted to return. Do not identify return with a share in the world to come. -/
namespace Talmud.ReturningDay
open Catalog

def returns (p : Person) (unchanged : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∨ (p = «shimon-bar-yochai» ∧ ¬unchanged)
theorem withAkiva (u : Prop) : (returns «shimon-bar-yochai» u ↔ returns «rabbi-akiva» u) ↔ u := by
  classical
  simp [returns,show «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» by decide,show «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» by decide,show «rabbi-akiva» ≠ «shimon-bar-yochai» by decide]
theorem withEliezer (u : Prop) : (returns «shimon-bar-yochai» u ↔ returns «rabbi-eliezer-b-hyrcanus» u) ↔ ¬u := by
  simp [returns,show «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
theorem separates (p : Person) (h : returns p False) (n : ¬returns p True) : p = «shimon-bar-yochai» :=
  h.elim (fun a => (n (.inl a)).elim) And.left

end Talmud.ReturningDay
