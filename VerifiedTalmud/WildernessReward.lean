import VerifiedTalmud.Catalog

namespace Talmud.WildernessReward
open Catalog
set_option autoImplicit false

def share (p : Person) (s j : Prop) := p=«rabbi-akiva» ∧ ¬s ∧ ¬j ∨ p=«rabbi-eliezer-b-hyrcanus» ∧ s

theorem difference (s j : Prop) (h : share «rabbi-akiva» s j ∨ share «rabbi-eliezer-b-hyrcanus» s j) : (j → share «rabbi-eliezer-b-hyrcanus» s j) ∧ (¬s → ¬j) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold share at *
  grind

theorem limits (s : Prop) : (share «rabbi-eliezer-b-hyrcanus» s True ∧ share «rabbi-eliezer-b-hyrcanus» s False) ↔ s := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold share at *
  grind

end Talmud.WildernessReward
