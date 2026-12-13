import VerifiedTalmud.Catalog

namespace Talmud.LateRecitations
open Catalog

/- SOURCE: Pesachim 107a:1–2.
MODELING: Compare two transmissions of Rava about delayed havdala. Use the English explanation of three days for the first report, leaving that duration a parameter in the general theorem. Count Sunday as day one. -/

def timely (p : Person) (longWindow day : Nat) :=
 1≤day ∧ ((p=rava ∧ day≤longWindow) ∨ (p=«amemar» ∧ day≤1))

theorem gap (n d : Nat) : timely rava n d ∧ ¬timely «amemar» n d ↔ 2≤d ∧ d≤n := by
  have ne : rava≠«amemar» := by decide
  unfold timely; grind

theorem three (d : Nat) : timely rava 3 d ∧ ¬timely «amemar» 3 d ↔ d=2 ∨ d=3 := by
  rw [gap]; omega

end Talmud.LateRecitations
