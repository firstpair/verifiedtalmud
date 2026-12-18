import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21a:19. The verse he expounds has one basket of good figs and one of bad. The flags mark very good figs and edible figs. The paragraph quotes only the first basket. -/
namespace Talmud.TwoBasketsOfFigs
open Catalog

def words : List String := ["ואמר", "רב", "חסדא", "דריש", "מרי", "בר", "מר", "מאי", "דכתיב", "(ירמיהו", "כד,", "א)", "והנה", "שני", "דודאי", "תאנים", "מועדים", "לפני", "היכל", "ה'", "הדוד", "(ה)", "אחד", "תאנים", "טובות", "מאד", "כתאני"]

abbrev baskets (good bad : Nat) : Nat := good + bad
abbrev goodBasket (veryGood edible : Bool) := veryGood && edible

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["ואמר", "רב", "חסדא", "דריש"]) else
  if p = «marei-b-mar» then decide ((words.drop 4).take 3 = ["מרי", "בר", "מר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 9).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (g b : Nat) :
    (participant «jeremiah» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «marei-b-mar» = true ∧
     (words.drop 13).take 3 = ["שני", "דודאי", "תאנים"]) ∧
    (g = 1 → b = 1 → baskets g b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold baskets
  omega

theorem consequence (e : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «marei-b-mar» = true ∧
     (words.drop 23).take 3 = ["תאנים", "טובות", "מאד"]) ∧
    (goodBasket true e = e ∧ goodBasket false e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoBasketsOfFigs
