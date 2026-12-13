import VerifiedTalmud.Catalog

namespace Talmud.PerforationDate
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 5:2:8.
MODELING: Model Zeira’s answer to Abun bar Hiyya on the present state of a pot with one permanent perforation, without retroactive crop rules. -/

def status (p : Person) (sow : Nat) (pierce : Nat) (now : Nat) := p=«rav-zera» ∧ sow<pierce ∧ pierce≤now

theorem changeSinceSowing (sow : Nat) (pierce : Nat) (now : Nat) : status «rav-zera» sow pierce now → 0<now-sow ∧ ¬status «rav-zera» sow pierce sow := by
  unfold status at *
  grind

theorem firstInstant (sow : Nat) (pierce : Nat) (now : Nat) : status «rav-zera» sow pierce now → (¬status «rav-zera» sow pierce (now-1) ↔ now=pierce) := by
  unfold status at *
  grind

end Talmud.PerforationDate
