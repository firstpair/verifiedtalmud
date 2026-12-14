import VerifiedTalmud.Catalog

namespace Talmud.PrayerOnRoad
open Catalog
set_option autoImplicit false

def advice (p : Person) (r u s : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((r ∨ u) ∧ ¬u ∧ (r → s))

theorem forced (r u s : Prop) (x : advice «rabbi-yose-b-chalafta» r u s) : r ∧ s := by
  unfold advice at *
  grind

theorem avoid (r u s : Prop) (x : advice «rabbi-yose-b-chalafta» r u s) : ¬advice «rabbi-yose-b-chalafta» r True s ∧ ¬advice «rabbi-yose-b-chalafta» r u False := by
  unfold advice at *
  grind

end Talmud.PrayerOnRoad
