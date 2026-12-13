import VerifiedTalmud.Catalog

namespace Talmud.SchoolAdmission
open Catalog

/- SOURCE: Bava Batra 21a:5.
MODELING: Read Rav's admission boundary in completed years. Isolate that threshold from later teaching practice. -/

def admitted (p : Person) (age : Nat) := p=rav ∧ age≥6

theorem waitingInterval (age : Nat) (years : Nat) : ¬admitted rav age → (admitted rav (age+years) ↔ years≥6-age) := by
  unfold admitted at *
  grind

theorem boundaryTransition (age : Nat) : ¬admitted rav age ∧ admitted rav (age+1) ↔ age=5 := by
  unfold admitted at *
  grind

end Talmud.SchoolAdmission
