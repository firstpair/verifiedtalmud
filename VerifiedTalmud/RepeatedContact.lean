import VerifiedTalmud.Catalog

namespace Talmud.RepeatedContact
open Catalog

/- SOURCE: Nazir 42b:2–5.
MODELING: Yosef cites Huna for repeat liability. The reconciliation distinguishes continued contact from separate contacts. Assume renewed warning and count breaks between otherwise continuous contacts. -/

def multiple (p : Person) (contacts : Nat) (breaks : Nat) := p=«rav-yosef-b-chiyya» ∧ (1<contacts ∧ 0<breaks)

theorem criterion (contacts : Nat) (breaks : Nat) (h : breaks<contacts) : ¬multiple «rav-yosef-b-chiyya» contacts breaks ↔ breaks=0 := by
  unfold multiple at *
  grind

theorem consequence (contacts : Nat) (breaks : Nat) : multiple «rav-yosef-b-chiyya» contacts (breaks+1) ∧ ¬multiple «rav-yosef-b-chiyya» contacts breaks ↔ 1<contacts ∧ breaks=0 := by
  unfold multiple at *
  grind

end Talmud.RepeatedContact
