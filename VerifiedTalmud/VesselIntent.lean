import VerifiedTalmud.Catalog

namespace Talmud.VesselIntent
open Catalog

/- SOURCE: Sukkah 50a:1–2.
MODELING: Yannai transmits Zeira’s possible account. Test measured water and intent as conditions for libation consecration against an independent observer concern about washing. This isolates two reasons to avoid overnight storage. -/

def avoid (reporter speaker : Person) (measure intent washing : Prop) := reporter=«rabbi-yannai» ∧ speaker=«rav-zera» ∧ ((measure ∧ intent) ∨ washing)

theorem addition (m i w : Prop) : avoid «rabbi-yannai» «rav-zera» m i w ∧ ¬(m ∧ i) ↔ w ∧ (¬m ∨ ¬i) := by
  unfold avoid at *
  grind

theorem oversize (i w : Prop) : avoid «rabbi-yannai» «rav-zera» False i w ↔ w := by
  unfold avoid at *
  grind

end Talmud.VesselIntent
