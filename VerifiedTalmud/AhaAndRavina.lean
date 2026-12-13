import VerifiedTalmud.Catalog
/-! 74b:9. SOURCE two anonymous assignments to Aha and Ravina. MODELING distinguish the recorded final rationale from identification of its speaker. -/
namespace Talmud.AhaAndRavina
open Catalog

def alternatives (allows : Person → Prop) := allows «rav-aha» ↔ ¬ allows «ravina-(i)»

theorem opposite (a : Person → Prop) (h : alternatives a) : a «ravina-(i)» ↔ ¬ a «rav-aha» := by
  unfold alternatives at h
  grind

theorem unknown (p : Prop) : ∃ a : Person → Prop, alternatives a ∧ (a «rav-aha» ↔ p) := by
  have n : «ravina-(i)» ≠ «rav-aha» := by decide
  refine ⟨fun t => if t = «rav-aha» then p else ¬ p, ?_⟩
  simp [alternatives,n]

theorem change (a : Person → Prop) : alternatives (fun t => ¬ a t) ↔ alternatives a := by
  unfold alternatives
  grind

end Talmud.AhaAndRavina
