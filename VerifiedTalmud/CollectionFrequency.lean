import VerifiedTalmud.Catalog

namespace Talmud.CollectionFrequency
open Catalog
set_option autoImplicit false

def requests (p : Person) (a b : Nat) := p=«rebbi-hilqiah» ∧ (a+b≤3)

theorem room (a b k : Nat) (x : requests «rebbi-hilqiah» a b) : (requests «rebbi-hilqiah» a (b+k) ↔ k≤3-(a+b)) ∧ (requests «rebbi-hilqiah» a b → b≤3-a) := by
  unfold requests at *
  grind

theorem full (a b : Nat) (x : requests «rebbi-hilqiah» a b) : (¬requests «rebbi-hilqiah» (a+1) b ↔ a+b=3) ∧ (¬requests «rebbi-hilqiah» a (b+1) ↔ a+b=3) := by
  unfold requests at *
  grind

end Talmud.CollectionFrequency
