import VerifiedTalmud.Catalog

namespace Talmud.IntentKinds
open Catalog

/- SOURCE: Zevachim 31b:7–9.
MODELING: Abaye allows the Rabbis' reading by using two intents of ordinary eating rather than counting a nonstandard act. Measure both portions on a common scale. -/

def intentKinds (p : Person) (a : Nat) (b : Nat) (unit : Nat) (usual : Prop) := p=abaye ∧ (usual ∧ unit≤a+b)

theorem criterion (a : Nat) (b : Nat) (unit : Nat) (usual : Prop) : intentKinds abaye a b unit usual ↔ usual ∧ unit-a≤b := by
  unfold intentKinds at *
  grind

theorem consequence (a : Nat) (usual : Prop) : intentKinds abaye a a (2*a) usual ↔ usual := by
  unfold intentKinds at *
  grind

end Talmud.IntentKinds
