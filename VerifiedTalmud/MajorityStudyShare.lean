import VerifiedTalmud.Catalog
/-! 33a:12. Count units of wisdom acquired from the teacher and elsewhere. Compare two candidates. -/
namespace Talmud.MajorityStudyShare
open Catalog

def majority (p : Person) (own others : Nat) := p = «rabbi-yehudah-b-ilai» ∧ others < own
theorem unique (a b c : Nat) (ha : majority «rabbi-yehudah-b-ilai» a (b+c)) : ¬ majority «rabbi-yehudah-b-ilai» b (a+c) := by
  simp [majority] at *; omega
theorem needed (a b extra : Nat) : majority «rabbi-yehudah-b-ilai» (a+extra) b ↔ b+1-a ≤ extra := by
  simp [majority]; omega

end Talmud.MajorityStudyShare
