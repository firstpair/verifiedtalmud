import VerifiedTalmud.Catalog

namespace Talmud.LinkedCostsInterpretation
open Catalog

/- SOURCE: Bava Kamma 85a:13–14.
MODELING: For the disputed related expenses compare Yehuda’s award for recovery costs alone with the Rabbis’ inclusion of lost earnings. Use additive nonnegative amounts. -/

def judah (p : Person) (costs : Nat) (award : Nat) := p=«rabbi-yehudah-b-ilai» ∧ award=costs

def other (costs : Nat) (wages : Nat) (award : Nat) := award=costs+wages

theorem hiddenDispute (costs : Nat) (wages : Nat) (award : Nat) : judah «rabbi-yehudah-b-ilai» costs award → (other costs wages award ↔ wages=0) := by
  unfold judah other at *
  grind

theorem recoveryOfDifference (costs : Nat) (wages : Nat) (award : Nat) : judah «rabbi-yehudah-b-ilai» costs award → ∀ n : Nat, other costs wages n → n-award=wages ∧ (award<n ↔ 0<wages) := by
  unfold judah other at *
  grind

end Talmud.LinkedCostsInterpretation
