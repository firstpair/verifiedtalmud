import VerifiedTalmud.Catalog

namespace Talmud.TwoVoices
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:1:6.
MODELING: Zeira’s initial blessing explanation modeled as targeting multiple readers. Compare the broader voice objection in the two mixed cases only. -/

def blessing (p : Person) (readers : Nat) := p=«rav-zera» ∧ readers>1

def voices (readers : Nat) (translators : Nat) := readers>1 ∨ translators>1

theorem reversedRoles  : voices 1 2 ∧ ¬blessing «rav-zera» 1 := by
  unfold blessing voices at *
  grind

theorem exactGap (readers : Nat) (translators : Nat) : readers+translators=3 → readers>0 → translators>0 → (voices readers translators ∧ ¬blessing «rav-zera» readers ↔ readers=1 ∧ translators=2) := by
  unfold blessing voices at *
  grind

end Talmud.TwoVoices
