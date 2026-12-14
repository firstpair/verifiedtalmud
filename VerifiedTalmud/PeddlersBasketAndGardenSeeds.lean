import VerifiedTalmud.Catalog
/-! 90a:11. A single act of carrying incurs one sin offering however many kinds it holds. The first Tanna measures garden seeds by less than the bulk of a dried fig, recorded by the flag; Rabbi Yehuda ben Beteira counts five seeds. -/
namespace Talmud.PeddlersBasketAndGardenSeeds
open Catalog

def words : List String := ["מתני׳", "המוציא", "קופת", "הרוכלין", "אף", "על", "פי", "שיש", "בה", "מינין", "הרבה", "אינו", "חייב", "אלא", "חטאת", "אחת", "זרעוני", "גינה", "פחות", "מכגרוגרת", "ר'", "יהודה", "בן", "בתירה", "אומר", "חמשה"]

abbrev sinOfferings (kinds : Nat) : Nat := min kinds 1
abbrev liable (benBetera : Bool) (seeds : Nat) (figBulk : Bool) : Bool := if benBetera then decide (5 ≤ seeds) else figBulk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 21).take 5 = ["יהודה", "בן", "בתירה", "אומר", "חמשה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 11).take 5 = ["אינו", "חייב", "אלא", "חטאת", "אחת"]) ∧
    (k > 0 → sinOfferings k = 1) := by
  refine ⟨by decide, ?_⟩
  unfold sinOfferings
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 16).take 4 = ["זרעוני", "גינה", "פחות", "מכגרוגרת"]) ∧
    (liable true 4 f = false ∧ liable true 5 f = true ∧ liable false 0 f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PeddlersBasketAndGardenSeeds
