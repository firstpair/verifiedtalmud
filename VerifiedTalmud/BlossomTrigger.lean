import VerifiedTalmud.Catalog

namespace Talmud.BlossomTrigger
open Catalog
set_option autoImplicit false

def fieldReading (p : Person) (b n : Nat) := p=«mar-zutra» ∧ 0<b ∧ b≤n

theorem contrast (b n : Nat) (x : fieldReading «mar-zutra» b n) (h : Prop) : ¬(h ∧ b>0) ↔ ¬h := by
  unfold fieldReading at *
  grind

theorem partialBatch (b n : Nat) (x : fieldReading «mar-zutra» b n) : b≠n ↔ 1≤b ∧ b<n := by
  unfold fieldReading at *
  grind

end Talmud.BlossomTrigger
