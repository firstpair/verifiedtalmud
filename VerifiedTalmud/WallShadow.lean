import VerifiedTalmud.Catalog

namespace Talmud.WallShadow
open Catalog

/- SOURCE: Yoma 28b:3.
MODELING: Safra’s description of Abraham’s afternoon prayer. Test opening only, within the same afternoon. -/

def opened (p : Person) (shade : Nat) (moment : Nat) := p=«rav-safra» ∧ shade≤moment

theorem waitInterval (shade : Nat) (moment : Nat) (delay : Nat) : ¬opened «rav-safra» shade moment → (opened «rav-safra» shade (moment+delay) ↔ shade-moment≤delay) := by
  unfold opened at *
  grind

theorem firstEligibleInstant (shade : Nat) (moment : Nat) : ¬opened «rav-safra» shade moment ∧ opened «rav-safra» shade (moment+1) ↔ shade=moment+1 := by
  unfold opened at *
  grind

end Talmud.WallShadow
