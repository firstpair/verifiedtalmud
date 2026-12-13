import VerifiedTalmud.Catalog

namespace Talmud.TempleGate
open Catalog
set_option autoImplicit false

def support (p : Person) (s t d : Nat) := p=«rebbi-yudan-antordiyya» ∧ (t<d ∧ d≤s)

theorem objection (s t d : Nat) (h : support «rebbi-yudan-antordiyya» s t d) : t<s ∧ ¬support «rebbi-yudan-antordiyya» t s d := by
  unfold support at *
  grind

theorem limit (s t : Nat) : (support «rebbi-yudan-antordiyya» s t s ↔ t<s) ∧ ¬support «rebbi-yudan-antordiyya» s t t := by
  unfold support at *
  grind

end Talmud.TempleGate
