import VerifiedTalmud.Catalog

namespace Talmud.EqualIncumbent
open Catalog

/- SOURCE: Berakhot 63a:11–12.
MODELING: Restrict attention to accepting the role, with an incumbent when occupied. Treat bar Kappara's positive exhortation as a sufficient circumstance and Abaye's negative inference as a further constraint, especially at parity. -/

def exhortation (p : Person) (qualified : Prop) (occupied : Prop) (accepts : Prop) := p=«bar-kappara» ∧ ((qualified ∧ ¬occupied) → accepts)

def comply (p : Person) (qualified occupied accepts : Prop) := p = abaye ∧ ((qualified ∧ ¬occupied) → accepts) ∧ (occupied → ¬accepts)

theorem forcedChoice (qualified : Prop) (occupied accepts : Prop) : qualified → (comply abaye qualified occupied accepts ↔ (accepts ↔ ¬occupied)) := by
  unfold comply at *
  grind

theorem effectAtParity (occupied : Prop) (accepts : Prop) : occupied → ((exhortation «bar-kappara» True occupied accepts ∧ ¬comply abaye True occupied accepts) ↔ accepts) := by
  unfold exhortation comply at *
  grind

end Talmud.EqualIncumbent
