import VerifiedTalmud.Catalog

namespace Talmud.AgentConsultationCategory
open Catalog

/- SOURCE: Nedarim 54a:1–4.
MODELING: Compare ordinary constituents of the cooking category with the disputed items on which an agent seeks permission. Restrict to scope of the vow, apart from Abaye's enforcement qualification. -/

def sages (ordinary : Prop) (consulted : Prop) := ordinary ∧ ¬consulted

def akivaRule (p : Person) (ordinary : Prop) (consulted : Prop) := p=Person.akiva ∧ (ordinary ∨ consulted)

theorem consultationWitness (ordinary : Prop) (consulted : Prop) : akivaRule Person.akiva ordinary consulted ∧ ¬sages ordinary consulted ↔ consulted := by
  unfold sages akivaRule at *
  grind

theorem noCandidate (ordinary : Prop) (consulted : Prop) : ¬akivaRule Person.akiva ordinary consulted ∧ ¬sages ordinary consulted ↔ ¬ordinary ∧ ¬consulted := by
  unfold sages akivaRule at *
  grind

end Talmud.AgentConsultationCategory
