import VerifiedTalmud.Catalog

namespace Talmud.KnownTitleRisk
open Catalog
set_option autoImplicit false

def recovery (p : Person) (a r : Nat) := p=«rav» ∧ r=a ∨ p=«shmuel-(amora)» ∧ r=0

theorem gap (a r : Nat) (x : recovery «rav» a r) : ¬recovery «shmuel-(amora)» a r ↔ a>0 := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold recovery at *
  grind

theorem enhancement (a b r : Nat) (x : recovery «rav» a r) : r<a+b ↔ b>0 := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold recovery at *
  grind

end Talmud.KnownTitleRisk
