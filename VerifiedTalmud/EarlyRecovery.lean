import VerifiedTalmud.Catalog

namespace Talmud.EarlyRecovery
open Catalog
set_option autoImplicit false

def timeline (p : Person) (h r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (h ∧ r)

theorem gap (h r : Prop) (x : timeline «rabbi-yehudah-b-ilai» h r) : h ∧ ¬(h ∧ ¬r) := by
  unfold timeline at *
  grind

theorem reverse (h r : Prop) (x : h) : (¬timeline «rabbi-yehudah-b-ilai» h r ↔ h ∧ ¬r) := by
  unfold timeline at *
  grind

end Talmud.EarlyRecovery
