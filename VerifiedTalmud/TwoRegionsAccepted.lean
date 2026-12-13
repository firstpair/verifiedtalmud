import VerifiedTalmud.Catalog

namespace Talmud.TwoRegionsAccepted
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:1:10.
MODELING: Compare Nahman's double report with the narrower attestation attributed to Yohanan. Silence about the other region is not rejection. -/

def both (p : Person) (kurd : Prop) (palmyra : Prop) := p=«rav-nachman-b-yaakov» ∧ kurd ∧ palmyra

def one (p : Person) (palmyra : Prop) := p=«rabbi-yochanan-b-napacha» ∧ palmyra

theorem asymmetry (kurd : Prop) (palmyra : Prop) : one «rabbi-yochanan-b-napacha» palmyra ∧ ¬both «rav-nachman-b-yaakov» kurd palmyra ↔ palmyra ∧ ¬kurd := by
  unfold both one at *
  grind

theorem combiningTheReports (kurd : Prop) (palmyra : Prop) : one «rabbi-yochanan-b-napacha» palmyra → (both «rav-nachman-b-yaakov» kurd palmyra ↔ ¬both «rav-nachman-b-yaakov» (¬kurd) palmyra) := by
  unfold both one at *
  grind

end Talmud.TwoRegionsAccepted
