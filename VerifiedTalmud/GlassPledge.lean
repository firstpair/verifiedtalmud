import VerifiedTalmud.Catalog

namespace Talmud.GlassPledge
open Catalog

/- SOURCE: Avodah Zarah 75b:16.
MODELING: Mar bar Rav Ashi gives two possible explanations for his father’s immersion of a pledged silver cup. Model evidential compatibility with a general acquisition theory or expected forfeiture. Neither inference is settled. -/

def accounts (p : Person) (sale : Prop) (forfeiture : Prop) := p=«mar-b-rav-ashi» ∧ (sale ∨ forfeiture)

theorem criterion (forfeiture : Prop) : (∀ s, accounts «mar-b-rav-ashi» s forfeiture → s) ↔ ¬forfeiture := by
  constructor
  · intro h x; exact h False ⟨rfl,Or.inr x⟩
  · unfold accounts; grind

theorem consequence (sale : Prop) (forfeiture : Prop) (h : ¬sale) : accounts «mar-b-rav-ashi» sale forfeiture ↔ forfeiture := by
  unfold accounts at *
  grind

end Talmud.GlassPledge
