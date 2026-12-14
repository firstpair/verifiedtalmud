import VerifiedTalmud.Catalog

namespace Talmud.PebblesAndClaimants
open Catalog
set_option autoImplicit false

def challenge (p : Person) (m c n : Prop) := p=«abaye» ∧ ((m ∧ c → n))

theorem gap (m c : Prop) : (challenge «abaye» m c False ∧ challenge «abaye» m c True ↔ ¬m ∨ ¬c) := by
  unfold challenge at *
  grind

theorem contrast (c n : Prop) (h : challenge «abaye» True c n) (k : ¬n) : ¬c ∧ ¬challenge «abaye» True True n := by
  unfold challenge at *
  grind

end Talmud.PebblesAndClaimants
