import VerifiedTalmud.Catalog

namespace Talmud.MajorityStructure
open Catalog

/- SOURCE: Nazir 50a:3.
MODELING: Rava supplies the case below the ordinary quarter-kav measure. Treat structural majority as independent of numeric majority and assume a positive total count. -/

def extra (p : Person) (frame : Prop) (part : Nat) (total : Nat) := p=rava ∧ (frame ∨ total<2*part)

theorem criterion (frame : Prop) (part : Nat) (total : Nat) (h : total=2*part) : extra rava frame part total ↔ frame := by
  unfold extra at *
  grind

theorem consequence (frame : Prop) (part : Nat) (total : Nat) : ¬extra rava frame part total ↔ ¬frame ∧ 2*part≤total := by
  unfold extra at *
  grind

end Talmud.MajorityStructure
