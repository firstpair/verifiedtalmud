import VerifiedTalmud.Catalog

namespace Talmud.TrustRedirect
open Catalog
set_option autoImplicit false

def redirect (p : Person) (a r : Prop) := (p=«rabbi-meir» ∧ ¬r) ∨ (p=«rabbi-yose-b-chalafta» ∧ (r ↔ a))

theorem common (a r : Prop) : (redirect «rabbi-meir» a r ∧ redirect «rabbi-yose-b-chalafta» a r) ↔ ¬a ∧ ¬r := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold redirect at *
  grind

theorem field (a r : Prop) (x : redirect «rabbi-yose-b-chalafta» a r) : (¬ redirect «rabbi-meir» a r ↔ a) ∧ redirect «rabbi-meir» a False := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold redirect at *
  grind

end Talmud.TrustRedirect
