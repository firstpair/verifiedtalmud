import VerifiedTalmud.Catalog

namespace Talmud.WorkAnimalsAndTrade
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 7:1:15.
MODELING: Compare the unqualified commercial restriction on scripturally forbidden food with the reply concerning animals raised for work. Treat the two prohibition sources as disjoint. -/

def naive (biblical : Prop) := biblical

def adjusted (biblical : Prop) (work : Prop) := biblical ∧ ¬work

theorem workException (biblical : Prop) (work : Prop) : ¬(naive biblical ↔ adjusted biblical work) ↔ biblical ∧ work := by
  unfold naive adjusted at *
  grind

theorem twoNoncoverageGrounds (biblical : Prop) (rabbinic : Prop) (work : Prop) : ¬(biblical ∧ rabbinic) → naive biblical → ¬adjusted biblical work → work ∧ ¬rabbinic := by
  unfold naive adjusted at *
  grind

end Talmud.WorkAnimalsAndTrade
