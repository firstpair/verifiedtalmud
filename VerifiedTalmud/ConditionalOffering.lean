import VerifiedTalmud.Catalog

namespace Talmud.ConditionalOffering
open Catalog

/- SOURCE: Nazir 59b:4–6.
MODELING: Ben Zoma conditionally assigns obligatory status to one of two burnt offerings thirty days apart. The other is voluntary. Track just the timing relevant to Yehoshua’s objection. -/

def due (p : Person) (pure : Bool) (start : Nat) := if p=«shimon-b-zoma» ∧ pure=true then start else start+30

theorem splitCase (b : Bool) (n : Nat) : n+30-due «shimon-b-zoma» b n=30 ↔ b=true := by
  cases b <;> simp [due]

theorem exclusive (b : Bool) (n : Nat) : due «shimon-b-zoma» b n=n ↔ due «shimon-b-zoma» b n≠n+30 := by
  cases b <;> simp [due]

end Talmud.ConditionalOffering
