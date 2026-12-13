import VerifiedTalmud.Catalog

namespace Talmud.LaundryWitness
open Catalog

/- SOURCE: Taanit 29b:3.
MODELING: Jobs in Rav’s household divided by intended wear during the restriction or later. Compare what each view alone would block. -/

def nahman (p : Person) (now : Nat) := p=«rav-nachman-b-yaakov» ∧ now=0

def sheshet (p : Person) (now : Nat) (later : Nat) := p=«rav-sheshet» ∧ now+later=0

theorem workloadDistinction (now : Nat) (later : Nat) : nahman «rav-nachman-b-yaakov» now ∧ ¬sheshet «rav-sheshet» now later ↔ now=0 ∧ 0<later := by
  unfold nahman sheshet at *
  grind

theorem idleCompatible (now : Nat) (later : Nat) : now+later=0 → nahman «rav-nachman-b-yaakov» now ∧ sheshet «rav-sheshet» now later := by
  unfold nahman sheshet at *
  grind

end Talmud.LaundryWitness
