import VerifiedTalmud.Catalog
/-! 33b:5. The incident distinguishes a prescribed step from an additional exposure. No causal generalization from the breakage. -/
namespace Talmud.BisnaVessels
open Catalog

def account (p : Person) (filled sun : Prop) :=
  (p = «rav-yitzhak-b-bisna» ∧ filled ∧ sun) ∨ (p = «rabbi-abba» ∧ filled ∧ ¬ sun)

theorem reconstruct (w s : Prop) : account «rav-yitzhak-b-bisna» w s ∨ account «rabbi-abba» w s ↔ w := by
  have h : «rav-yitzhak-b-bisna» ≠ «rabbi-abba» := by decide
  unfold account
  grind

theorem contested (w s : Prop) (h : account «rav-yitzhak-b-bisna» w s) : account «rabbi-abba» w (¬ s) := by
  have n : «rav-yitzhak-b-bisna» ≠ «rabbi-abba» := by decide
  unfold account at h ⊢
  grind

end Talmud.BisnaVessels
