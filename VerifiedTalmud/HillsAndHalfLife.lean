import VerifiedTalmud.Catalog

namespace Talmud.HillsAndHalfLife
open Catalog

/- SOURCE: Eruvin 56a:3.
MODELING: Preserve the correction of Rav's report from death to aging halfway through a lifetime. Model a positive reference span with death at its end only to distinguish the two readings. No empirical prediction is implied. -/

def corrected (p : Person) (normal : Nat) (aged : Nat) := p=rav ∧ 0<normal ∧ 2*aged=normal

def literal (normal : Nat) (died : Nat) := 2*died=normal

theorem distinguishingEvent (normal : Nat) (aged : Nat) (died : Nat) : corrected rav normal aged → died=normal → died-aged=aged ∧ ¬literal normal died := by
  unfold corrected literal at *
  grind

theorem hiddenPremise (normal : Nat) (aged : Nat) (died : Nat) : corrected rav normal aged → (literal normal died ↔ died=aged) := by
  unfold corrected literal at *
  grind

end Talmud.HillsAndHalfLife
