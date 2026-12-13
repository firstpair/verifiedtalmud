import VerifiedTalmud.Catalog

namespace Talmud.ReplantedOnion
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:3:6.
MODELING: Use a common unit for old and new material. Compare Yannai's majority criterion with Zeira's objection for seeds that survive. Assume all other requirements satisfied. -/

def majority (p : Person) (original : Nat) (growth : Nat) := p=«rabbi-yannai» ∧ growth>original

def seedTest (p : Person) (original : Nat) (growth : Nat) (persists : Prop) := p=«rav-zera» ∧ ¬persists ∧ growth>original

theorem preciseDivergence (original : Nat) (growth : Nat) (persists : Prop) : ¬(majority «rabbi-yannai» original growth ↔ seedTest «rav-zera» original growth persists) ↔ persists ∧ original<growth := by
  unfold majority seedTest at *
  grind

theorem noQuantitySuffices (original : Nat) (extra : Nat) : extra>0 → majority «rabbi-yannai» original (original+extra) ∧ ¬seedTest «rav-zera» original (original+extra) True := by
  unfold majority seedTest at *
  grind

end Talmud.ReplantedOnion
