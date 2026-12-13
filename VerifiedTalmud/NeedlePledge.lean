import VerifiedTalmud.Catalog

namespace Talmud.NeedlePledge
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:20.
MODELING: Shmuel’s needle example and separate court exemption. Compare actual possession with a hypothetical full-value pledge threshold. Only classification of the exemption is at issue. -/

def excepted (p : Person) (secured : Prop) (court : Prop) := p=«shmuel-(amora)» ∧ (secured ∨ court)

def fullValue (value : Nat) (debt : Nat) (secured : Prop) (court : Prop) := court ∨ secured ∧ debt≤value

theorem smallPledge (value : Nat) (debt : Nat) (secured : Prop) (court : Prop) : excepted «shmuel-(amora)» secured court ∧ ¬fullValue value debt secured court ↔ secured ∧ ¬court ∧ value<debt := by
  unfold excepted fullValue at *
  grind

theorem independentRoute (value : Nat) (debt : Nat) (secured : Prop) (court : Prop) : court → excepted «shmuel-(amora)» secured court ∧ fullValue value debt secured court := by
  unfold excepted fullValue at *
  grind

end Talmud.NeedlePledge
