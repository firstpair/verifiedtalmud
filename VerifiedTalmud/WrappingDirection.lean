import VerifiedTalmud.Catalog

namespace Talmud.WrappingDirection
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 3:1:8–9.
MODELING: Compare Torah or Humash to Prophets or Writings. Restrict to cross-class wrapping. Keep the sale-direction rule separate from actual use. -/

def allowedUse (bookHigh : Prop) (wrapHigh : Prop) := bookHigh ∨ ¬wrapHigh

def reversed (bookHigh : Prop) (wrapHigh : Prop) := wrapHigh ∨ ¬bookHigh

theorem oneDirection (bookHigh : Prop) (wrapHigh : Prop) : ¬(bookHigh ↔ wrapHigh) → (allowedUse bookHigh wrapHigh ↔ bookHigh ∧ ¬wrapHigh) := by
  unfold allowedUse at *
  grind

theorem nonreciprocity (bookHigh : Prop) (wrapHigh : Prop) : allowedUse bookHigh wrapHigh ∧ reversed bookHigh wrapHigh ↔ (bookHigh ↔ wrapHigh) := by
  unfold allowedUse reversed at *
  grind

end Talmud.WrappingDirection
