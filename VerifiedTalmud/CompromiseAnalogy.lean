import VerifiedTalmud.Catalog

namespace Talmud.CompromiseAnalogy
open Catalog

/- SOURCE: Sanhedrin 6a:6–7.
MODELING: Model capacity to appoint a panel under the reply that both parties require three for judgment but only Meir carries that size over to compromise. -/

def judgment (size : Nat) := 3≤size

def meir (p : Person) (size : Nat) := p=«rabbi-meir» ∧ 3≤size

def sages (size : Nat) := 1≤size

theorem contrastInterval (size : Nat) : sages size ∧ ¬meir «rabbi-meir» size ↔ (size=1 ∨ size=2) ∧ ¬judgment size := by
  unfold judgment meir sages at *
  grind

theorem twoPersonCase (size : Nat) : sages size → ¬judgment size → (meir «rabbi-meir» (size+1) ↔ size=2) := by
  unfold judgment meir sages at *
  grind

end Talmud.CompromiseAnalogy
