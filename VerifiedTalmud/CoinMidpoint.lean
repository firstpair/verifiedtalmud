import VerifiedTalmud.Catalog

namespace Talmud.CoinMidpoint
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 7:1:1–2.
MODELING: For a shekel and voluntary gifts, model the suggested tie explanation by the destination of a deceased contributor’s designated shekel. This identifies one explanation rather than excluding the alternative rationale. -/

def destination (p : Person) (gift : Prop) :=
  p = «shmuel-(amora)» ∧ gift
def award (toTax toGift : Nat) (tie : Prop) :=
  toGift < toTax ∨ (toGift = toTax ∧ tie)

theorem tieRule (a b : Nat) (g : Prop) (h : destination «shmuel-(amora)» g) :
    award a b g ↔ b ≤ a := by
  simp [award,h.2]
  <;> omega

theorem changed (a b : Nat) (g : Prop) (h : destination «shmuel-(amora)» g) :
    (award a b g ∧ ¬ award a b False) ↔ a = b := by
  rw [tieRule a b g h]
  simp [award]
  <;> omega

theorem crossing (a b extra : Nat) (g : Prop) (h : destination «shmuel-(amora)» g)
    (old : award a b g) :
    ¬ award a (b+extra) g ↔ a-b < extra := by
  rw [tieRule a b g h] at old
  rw [tieRule a (b+extra) g h]
  omega

end Talmud.CoinMidpoint
