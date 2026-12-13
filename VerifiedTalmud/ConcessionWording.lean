import VerifiedTalmud.Catalog

namespace Talmud.ConcessionWording
open Catalog

/- SOURCE: Yevamot 44a:15–21.
MODELING: Compare the proposed inference that Rabbi Akiva's first list already mentions a relative of a divorcee with the alternative explanation from parallel wording. -/

def strict (p : Person) (concession : Prop) (mentioned : Prop) := p=Person.akiva ∧ (concession → mentioned)

def alternative (concession : Prop) (mentioned : Prop) (parallel : Prop) := concession → mentioned ∨ parallel

theorem nonexclusiveEvidence (concession : Prop) (mentioned : Prop) (parallel : Prop) : mentioned → strict Person.akiva concession mentioned ∧ alternative concession mentioned parallel := by
  unfold strict alternative at *
  grind

theorem counterreading (concession : Prop) (mentioned : Prop) (parallel : Prop) : alternative concession mentioned parallel ∧ ¬strict Person.akiva concession mentioned ↔ concession ∧ ¬mentioned ∧ parallel := by
  unfold strict alternative at *
  grind

end Talmud.ConcessionWording
