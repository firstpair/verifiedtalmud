import VerifiedTalmud.Catalog

namespace Talmud.ReservedFraction
open Catalog

/- SOURCE: Jerusalem Talmud Peah 3:8:1–2.
MODELING: Compare a specified retained plot with the unspecified fractional reservation in Simeon’s statement. Use whole ticks for an estate divisible into ten thousand equal units. Assume the specified plot is land and the fractional exception is not localized. -/

def release (p : Option Person) (plot fraction : Prop) :=
  ¬fraction ∧ (¬plot ∨ p=some «shimon-bar-yochai»)

theorem disputed (l f : Prop) :
    (release (some «shimon-bar-yochai») l f ∧ ¬release none l f) ↔ l ∧ ¬f := by
  unfold release
  grind

theorem magnitude (q : Nat) (hq : 0<q) :
    10000*q-q=9999*q ∧ 0<10000*q-q ∧ ¬release (some «shimon-bar-yochai») False True := by
  simp [release]
  omega

theorem amountOnly :
    ¬∃ rule : Nat → Prop, ∀ q : Nat, q>0 →
      (rule q ↔ release (some «shimon-bar-yochai») True False) ∧
      (rule q ↔ release (some «shimon-bar-yochai») False True) := by
  rintro ⟨r,h⟩
  have a := h 1 (by decide)
  simp [release] at a

end Talmud.ReservedFraction
