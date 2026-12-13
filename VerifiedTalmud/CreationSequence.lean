import VerifiedTalmud.Catalog

namespace Talmud.CreationSequence
open Catalog
set_option autoImplicit false

/-! DISPUTE 12a:16–18. Distinguish the named reconciliation
from both schools and the Sages' simultaneous creation. -/
inductive Reading where | shammai | hillel | sages | named (p : Person)
def fits (r : Reading) (h e hSpread eSpread : Nat) :=
  match r with
  | .shammai => h < e
  | .hillel => e < h
  | .sages => h = e
  | .named p => p = «rabbi-shimon-b-lakish» ∧ h < e ∧ eSpread < hSpread

theorem unique_overlap (h e x y : Nat)
    (k : fits (.named «rabbi-shimon-b-lakish») h e x y) :
    fits .shammai h e x y ∧ ¬ fits .hillel h e x y ∧ ¬ fits .sages h e x y := by
  simp [fits] at *
  omega

theorem no_uniform_delay (h e x y : Nat)
    (k : fits (.named «rabbi-shimon-b-lakish») h e x y) :
    ¬∃ d : Nat, x = h+d ∧ y = e+d := by
  simp [fits] at k
  rintro ⟨d,a,b⟩
  omega

theorem reversal_threshold (h e a b : Nat) :
    fits (.named «rabbi-shimon-b-lakish») h e (h+a) (e+b) ↔
      h < e ∧ e-h+b < a := by
  simp [fits]
  omega

theorem extension (h e : Nat) :
    (∃ x y, e ≤ y ∧ fits (.named «rabbi-shimon-b-lakish») h e x y)
      ↔ fits .shammai h e 0 0 := by
  simp [fits]
  constructor
  · rintro ⟨x,y,k⟩
    omega
  · intro k
    exact ⟨e+1,e,by omega⟩

end Talmud.CreationSequence
