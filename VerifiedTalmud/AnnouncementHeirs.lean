import VerifiedTalmud.Catalog

namespace Talmud.AnnouncementHeirs
open Catalog
set_option autoImplicit false

def announce (d c : Prop) := (¬d ∨ c)

theorem heir (d c : Prop) : (announce d c ∧ ¬announce d False) ↔ d ∧ c := by
  unfold announce at *
  grind

theorem uncertainty (d c : Prop) (h : d) : ¬(announce d c ↔ announce d (¬c)) := by
  unfold announce at *
  grind

end Talmud.AnnouncementHeirs
