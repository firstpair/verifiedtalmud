import VerifiedTalmud.Catalog

namespace Talmud.FallenAndDoubtful
open Catalog

/- SOURCE: Berakhot 25a:15–16.
MODELING: Model the discussion following Yonatan as distinguishing an active stream from what has fallen. The latter prohibition is taken to apply rabbinically to certainty alone. Yonatan is the local unqualified name. -/

def torah (p : Person) (stream : Prop) := p=«rabbi-yonatan» ∧ stream

def combined (stream : Prop) (definite : Prop) := stream ∨ (¬stream ∧ definite)

theorem discriminatingCase (stream : Prop) (definite : Prop) : combined stream definite ∧ ¬torah «rabbi-yonatan» stream ↔ definite ∧ ¬stream := by
  unfold torah combined at *
  grind

theorem scopeOfDoubt (stream : Prop) : (combined stream True ∧ ¬combined stream False) ↔ ¬torah «rabbi-yonatan» stream := by
  unfold torah combined at *
  grind

end Talmud.FallenAndDoubtful
