import VerifiedTalmud.Catalog

namespace Talmud.TefillinTouches
open Catalog

/- SOURCE: Sukkah 46a:6.
MODELING: Pappi’s practice compared with that of Ashi’s school. Count one handling per donning and additional independent touches. -/

def first (p : Person) (donnings : Nat) (count : Nat) := p=«rav-pappi» ∧ count=donnings

def second (donnings : Nat) (extra : Nat) (count : Nat) := count=donnings+extra

theorem agreementBoundary (donnings : Nat) (extra : Nat) (count : Nat) : first «rav-pappi» donnings count → (second donnings extra count ↔ extra=0) := by
  unfold first second at *
  grind

theorem excessThreshold (donnings : Nat) (extra : Nat) (count : Nat) : second donnings extra count → (2*donnings<count ↔ donnings<extra) := by
  unfold second at *
  grind

end Talmud.TefillinTouches
