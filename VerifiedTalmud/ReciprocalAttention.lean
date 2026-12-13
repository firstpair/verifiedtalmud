import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalAttention
open Catalog

/- SOURCE: Shabbat 63a:23.
MODELING: Lakish’s joint listening condition. Keep the two directions explicit and do not infer either from the promised outcome. -/

def claim (p : Person) (listensA : Prop) (listensB : Prop) (heard : Prop) := p=«rabbi-shimon-b-lakish» ∧ (listensA ∧ listensB → heard)

theorem oneDirectionMissing (listensA : Prop) (listensB : Prop) (heard : Prop) : claim «rabbi-shimon-b-lakish» listensA listensB heard → listensA → ¬heard → ¬listensB := by
  unfold claim at *
  grind

theorem insufficientWeakening (listensA : Prop) (listensB : Prop) : listensA → ¬listensB → claim «rabbi-shimon-b-lakish» listensA listensB True ∧ claim «rabbi-shimon-b-lakish» listensA listensB False := by
  unfold claim at *
  grind

end Talmud.ReciprocalAttention
