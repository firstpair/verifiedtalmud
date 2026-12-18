import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 62a:17. The aligned translation expands the abbreviation as Rav. False denotes the first of the two terms. Rav Asi repeats the bundle of fragrant herbs. His short name is left without a patronymic. -/
namespace Talmud.TheBroochAndTheBundleOfHerbs
open Catalog

def words : List String := ["ולא", "בכוליאר", "ולא", "בכובלת:", "מאי", "כוליאר", "א\"ר", "מכבנתא", "כובלת", "אמר", "רב", "חומרתא", "דפילון", "וכן", "אמר", "רב", "אסי", "חומרתא", "דפילון"]

inductive Gloss where | brooch | herbs deriving DecidableEq
abbrev ravGloss (kovelet : Bool) := if kovelet then Gloss.herbs else Gloss.brooch

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "חומרתא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 15).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase  :
    (participant «rav-assi» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["מאי", "כוליאר", "א\"ר", "מכבנתא"]) ∧
    (ravGloss false = .brooch)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (participant «rav-assi» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 8).take 11 = ["כובלת", "אמר", "רב", "חומרתא", "דפילון", "וכן", "אמר", "רב", "אסי", "חומרתא", "דפילון"]) ∧
    (ravGloss k = .herbs ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheBroochAndTheBundleOfHerbs
