import VerifiedTalmud.Catalog

namespace Talmud.SupplicationLength
open Catalog

/- SOURCE: Avodah Zarah 8a:4.
MODELING: Compare express permission through the cited length after the Amidah to a reading limited to the specified blessing. No maximum inferred for longer prayers. -/

def supported (p : Person) (textLen : Nat) (orderLen : Nat) (after : Prop) (inside : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (inside ∨ after ∧ textLen≤orderLen)

theorem locationExtension (textLen : Nat) (orderLen : Nat) (after : Prop) (inside : Prop) : supported «rabbi-yehoshua-b-levi» textLen orderLen after inside ∧ ¬inside ↔ ¬inside ∧ after ∧ textLen≤orderLen := by
  unfold supported at *
  grind

theorem roomForMore (textLen : Nat) (orderLen : Nat) (addition : Nat) (after : Prop) (inside : Prop) : supported «rabbi-yehoshua-b-levi» textLen orderLen after inside → ¬inside → (supported «rabbi-yehoshua-b-levi» (textLen+addition) orderLen after inside ↔ addition≤orderLen-textLen) := by
  unfold supported at *
  grind

end Talmud.SupplicationLength
