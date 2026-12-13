import VerifiedTalmud.Catalog

namespace Talmud.BendingPayment
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 2:4:1–2.
MODELING: Contrast benefit payment with Rav’s full damage measure for the specified change of posture. No universal classification of shop entrances is assumed. -/

def bendingPayment (p : Person) (changed : Prop) (benefit : Nat) (damage : Nat) (paid : Nat) := p=rav ∧ ((changed ∧ paid=damage) ∨ (¬changed ∧ paid=benefit))

theorem criterion (benefit : Nat) (damage : Nat) (paid : Nat) : bendingPayment rav True benefit damage paid ∧ bendingPayment rav False benefit damage paid ↔ benefit=damage ∧ paid=damage := by
  unfold bendingPayment at *
  grind

theorem consequence (changed : Prop) (benefit : Nat) (damage : Nat) (paid : Nat) (h : bendingPayment rav changed benefit damage paid) (d : benefit<damage) : paid>benefit ↔ changed := by
  unfold bendingPayment at *
  grind

end Talmud.BendingPayment
