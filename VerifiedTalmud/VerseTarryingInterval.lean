import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 16b:8. Rabbi Shimon ben Pazi is named among disputants comparing a whole verse to its final portion.
MODEL: Model the pair without assigning the views to speakers. Assume additive recitation times for prefix and suffix and an inclusive threshold. Other transmitted names vary.
-/
namespace Talmud.VerseTarryingInterval
open Catalog

def test (v : Person) (f : Prop) (p s t : Nat) := v=«rabbi-shimon-b-pazzi» ∧ ((f → s+p≤t) ∧ s≤t)

theorem criterion (p s t : Nat) :
    test «rabbi-shimon-b-pazzi» False p s t ∧ ¬test «rabbi-shimon-b-pazzi» True p s t ↔ s≤t ∧ t-s<p := by
  simp [test] at * <;> grind

theorem boundary (p s t : Nat) (h : test «rabbi-shimon-b-pazzi» False p s t) :
    test «rabbi-shimon-b-pazzi» True p s (t+p) ∧ (test «rabbi-shimon-b-pazzi» True p s t ↔ p≤t-s) := by
  simp [test] at * <;> grind

end Talmud.VerseTarryingInterval
