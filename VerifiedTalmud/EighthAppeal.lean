import VerifiedTalmud.Catalog

namespace Talmud.EighthAppeal
open Catalog

/- SOURCE: Sotah 10b:15.
MODELING: Within the homily on Absalom count one appeal per chamber and allow either account of the last appeal. The two last-appeal explanations are alternatives. -/

def appeals (p : Person) (chambers : Nat) (remaining : Nat) (other : Nat) := p=«absalom» ∧ chambers=7 ∧ chambers+remaining+other=8

theorem noDoubleCount (chambers : Nat) (remaining : Nat) (other : Nat) : appeals «absalom» chambers remaining other → remaining=0 ∨ other=0 := by
  unfold appeals at *
  grind

theorem residualAlternative (chambers : Nat) (remaining : Nat) (other : Nat) : appeals «absalom» chambers remaining other → (remaining=0 ↔ other=1) := by
  unfold appeals at *
  grind

end Talmud.EighthAppeal
