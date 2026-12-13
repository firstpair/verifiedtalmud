import VerifiedTalmud.Catalog

namespace Talmud.SolsticeWindows
open Catalog

/- SOURCE: Avodah Zarah 8a:6.
MODELING: Use whole days strictly before and after the solstice. Do not choose a civil date or conflate Hanan bar Rava with a similarly named authority. -/

def earlier (day : Nat) (pivot : Nat) := day<pivot ∧ pivot≤day+8

def later (day : Nat) (pivot : Nat) := pivot<day ∧ day≤pivot+8

theorem reflectedWindows (pivot : Nat) (offset : Nat) : offset≤pivot → (earlier (pivot-offset) pivot ∧ later (pivot+offset) pivot ↔ 0<offset ∧ offset≤8) := by
  unfold earlier later at *
  grind

theorem excludedCenter (day : Nat) (pivot : Nat) : day≤pivot+8 → pivot≤day+8 → (¬earlier day pivot ∧ ¬later day pivot ↔ day=pivot) := by
  unfold earlier later at *
  grind

end Talmud.SolsticeWindows
