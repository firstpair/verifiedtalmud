import VerifiedTalmud.Catalog

namespace Talmud.EnclosureConduct
open Catalog
set_option autoImplicit false

def walk (p : Person) (d w : Nat) := d≤w ∧ (p=«rabban-gamliel» ∨ p=«rabbi-akiva» ∧ d≤4)

theorem gap (d w : Nat) : (walk «rabban-gamliel» d w ∧ ¬walk «rabbi-akiva» d w) ↔ 4<d ∧ d≤w := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold walk at *
  grind

theorem agreement (w : Nat) : (∀ d, walk «rabban-gamliel» d w ↔ walk «rabbi-akiva» d w) ↔ w≤4 := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold walk at *
  grind

end Talmud.EnclosureConduct
