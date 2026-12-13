import VerifiedTalmud.Catalog

namespace Talmud.JerichoVoice
open Catalog

/- SOURCE: Yoma 39b:11.
MODELING: Rabbah bar bar Hana’s ten parasangs. Use an upper bound for distance audible on this occasion only. -/

def distance (p : Person) (span : Nat) := p=«rabbah-bar-bar-chanah» ∧ span=10

def hearing (span : Nat) (reach : Nat) := span≤reach

theorem minimumBound (span : Nat) (reach : Nat) : distance «rabbah-bar-bar-chanah» span → hearing span reach → 10≤reach := by
  unfold distance hearing at *
  grind

theorem slack (span : Nat) (reach : Nat) (remaining : Nat) : distance «rabbah-bar-bar-chanah» span → reach=span+remaining → (remaining>0 ↔ reach>10) := by
  unfold distance at *
  grind

end Talmud.JerichoVoice
