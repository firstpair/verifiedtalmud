import VerifiedTalmud.Catalog

namespace Talmud.WritFractions
open Catalog

/- SOURCE: Bava Kamma 70a:5–6.
MODELING: Encode Abaye’s listed partial grants in twelfths. Compare standing over the whole with the granted share. Exclusion means only absence from this list. -/

def grant (p : Person) (share scope : Nat) := p=abaye ∧ (share=6 ∨ share=4 ∨ share=3) ∧ scope=12

theorem bound (s t : Nat) (h : grant abaye s t) : 2*s≤t ∧ t≤4*s := by
  unfold grant at *
  grind

theorem quarter (s t : Nat) (h : grant abaye s t) : t-s=9 ↔ s=3 := by
  unfold grant at *
  grind

end Talmud.WritFractions
