import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SpoiledFigs
open Catalog

/- SOURCE: Bava Batra 19b:12.
MODELING: Shmuel excludes ordinary removal for consumption by taking the figs as spoiled. Model stable obstruction conditional on sufficient coverage and no other reason for removal. -/

def spoiledFigs (p : Person) (spoiled : Prop) (coverage : Nat) (opening : Nat) := p=«shmuel-(amora)» ∧ (spoiled ∧ opening≤coverage)

def attribution12 : List String := ["גרוגרות", "הא", "חזו", "ליה", "אמר", "שמואל", "בשהתריפו", "וכן", "תני", "רבה", "בר", "אבוה", "בשהתריפו"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((attribution12.drop 9).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem criterion (spoiled : Prop) (coverage : Nat) (opening : Nat) (h : spoiled) (b : Nat) : (participant «rabbah-b-avuha» = true) ∧
    (spoiledFigs «shmuel-(amora)» spoiled (coverage+b) opening ↔ opening-coverage≤b) := by
  refine ⟨by decide, ?_⟩
  unfold spoiledFigs at *
  grind

theorem consequence (spoiled : Prop) (coverage : Nat) (opening : Nat) (n : Nat) : (participant «rabbah-b-avuha» = true) ∧
    (spoiledFigs «shmuel-(amora)» spoiled (coverage+n) (opening+n) ↔ spoiledFigs «shmuel-(amora)» spoiled coverage opening) := by
  refine ⟨by decide, ?_⟩
  unfold spoiledFigs at *
  grind

end Talmud.SpoiledFigs
