import VerifiedTalmud.Catalog

namespace Talmud.SpoiledFigs
open Catalog

/- SOURCE: Bava Batra 19b:12.
MODELING: Shmuel excludes ordinary removal for consumption by taking the figs as spoiled. Model stable obstruction conditional on sufficient coverage and no other reason for removal. -/

def spoiledFigs (p : Person) (spoiled : Prop) (coverage : Nat) (opening : Nat) := p=«shmuel-(amora)» ∧ (spoiled ∧ opening≤coverage)

theorem criterion (spoiled : Prop) (coverage : Nat) (opening : Nat) (h : spoiled) (b : Nat) : spoiledFigs «shmuel-(amora)» spoiled (coverage+b) opening ↔ opening-coverage≤b := by
  unfold spoiledFigs at *
  grind

theorem consequence (spoiled : Prop) (coverage : Nat) (opening : Nat) (n : Nat) : spoiledFigs «shmuel-(amora)» spoiled (coverage+n) (opening+n) ↔ spoiledFigs «shmuel-(amora)» spoiled coverage opening := by
  unfold spoiledFigs at *
  grind

end Talmud.SpoiledFigs
