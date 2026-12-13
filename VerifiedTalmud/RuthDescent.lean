import VerifiedTalmud.Catalog

namespace Talmud.RuthDescent
open Catalog

/- SOURCE: Sanhedrin 105b:12.
MODELING: Generation indices in Yose bar Huna’s lineage, with Eglon the grandson of Balaq and Ruth his daughter. No claim about elapsed years. -/

def line (p : Person) (ancestor : Nat) (eglon : Nat) (ruthGen : Nat) := p=«ruth» ∧ eglon=ancestor+2 ∧ ruthGen=eglon+1

theorem generationGap (ancestor : Nat) (eglon : Nat) (ruthGen : Nat) : line «ruth» ancestor eglon ruthGen → ruthGen=ancestor+3 := by
  unfold line at *
  grind

theorem recoverIntermediate (ancestor : Nat) (eglon : Nat) (ruthGen : Nat) : line «ruth» ancestor eglon ruthGen → ruthGen-1=eglon ∧ eglon-ancestor=2 := by
  unfold line at *
  grind

end Talmud.RuthDescent
