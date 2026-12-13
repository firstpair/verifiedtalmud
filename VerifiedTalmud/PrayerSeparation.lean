import VerifiedTalmud.Catalog

namespace Talmud.PrayerSeparation
open Catalog
set_option autoImplicit false

def distance (p : Person) (s t : Nat) := p=«rebbi-samuel-b-halaphta» ∧ (s+4≤t)

theorem combine (s t u : Nat) (x : distance «rebbi-samuel-b-halaphta» s t) (y : distance «rebbi-samuel-b-halaphta» t u) : s+8≤u ∧ distance «rebbi-samuel-b-halaphta» s u := by
  unfold distance at *
  grind

theorem remaining (s t k : Nat) (x : s≤t) : distance «rebbi-samuel-b-halaphta» s (t+k) ↔ 4-(t-s)≤k := by
  unfold distance at *
  grind

end Talmud.PrayerSeparation
