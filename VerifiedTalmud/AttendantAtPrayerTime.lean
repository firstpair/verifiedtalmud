import VerifiedTalmud.Catalog

namespace Talmud.AttendantAtPrayerTime
open Catalog
set_option autoImplicit false

def split (p : Person) (a b : Prop) := p=«rav-sheshet» ∧ (a≠b)

theorem infer (a b : Prop) (x : split «rav-sheshet» a b) : (a ↔ ¬b) ∧ (split «rav-sheshet» b a) := by
  unfold split at *
  grind

theorem alternatives : split «rav-sheshet» True False ∧ split «rav-sheshet» False True := by
  unfold split at *
  grind

end Talmud.AttendantAtPrayerTime
