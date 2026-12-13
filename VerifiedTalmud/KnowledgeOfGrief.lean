import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeOfGrief
open Catalog

/- SOURCE: Berakhot 18b:4–6.
MODELING: The proposed distinction applied to Hiyya, about whom his sons ask. Treat this as a local answer in the dialogue. -/

def answer (p : Person) (self : Prop) (sons : Prop) := p=«rabbi-chiyya» ∧ self ∧ ¬sons

theorem noGeneralization (self : Prop) (sons : Prop) : answer «rabbi-chiyya» self sons → ¬(self → sons) := by
  unfold answer at *
  grind

theorem noBlanketIgnorance (self : Prop) (sons : Prop) : answer «rabbi-chiyya» self sons ↔ ¬(¬sons → ¬self ∧ ¬sons) := by
  unfold answer at *
  grind

end Talmud.KnowledgeOfGrief
