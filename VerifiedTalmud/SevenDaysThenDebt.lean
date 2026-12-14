import VerifiedTalmud.Catalog

namespace Talmud.SevenDaysThenDebt
open Catalog
set_option autoImplicit false

def rejoiced (p : Person) (s d e : Nat) := p=«rav-yosef-b-chiyya» ∧ (s+7≤d ∧ d<e)

theorem interval (s d e : Nat) (x : rejoiced «rav-yosef-b-chiyya» s d e) : 8≤e-s ∧ s<d := by
  unfold rejoiced at *
  grind

theorem remaining (s d e : Nat) (x : rejoiced «rav-yosef-b-chiyya» s d e) : e-s=7+(d-(s+7))+(e-d) := by
  unfold rejoiced at *
  grind

end Talmud.SevenDaysThenDebt
