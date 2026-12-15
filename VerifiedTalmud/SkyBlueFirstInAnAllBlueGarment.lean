import VerifiedTalmud.Catalog
/-! 38b:6–8. String 0 is white, 1 sky-blue; the flag says the garment is entirely sky-blue. On an ordinary garment the white comes first, from the same kind as the corner, though putting the blue first is no flaw. Rami bar Ḥama: for a garment wholly of sky-blue wool, the sky-blue string goes first, since it is of the same kind as the corner. -/
namespace Talmud.SkyBlueFirstInAnAllBlueGarment
open Catalog

def paragraph6 : List String := ["מ\"ט", "הכנף", "מין", "כנף", "ואי", "אקדים", "תכלת", "ללבן", "לית", "לן", "בה"]
def paragraph7 : List String := ["תינח", "לבן", "דאינו", "מעכב", "את", "התכלת", "תכלת", "דאינה", "מעכבת", "את", "הלבן", "מאי", "היא"]
def paragraph8 : List String := ["אמר", "ליה", "רמי", "בר", "חמא", "לא", "נצרכא", "אלא", "לטלית", "שכולה", "תכלת", "דמצוה", "לאקדומי", "תכלת", "ברישא", "דהכנף", "מין", "כנף", "ואי", "אקדים", "לבן", "ברישא", "לית", "לן", "בה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev ideal (first : Nat) (allBlue : Bool) : Bool := if allBlue then first == 1 else first == 0

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 26).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 1).take 10 = ["הכנף", "מין", "כנף", "ואי", "אקדים", "תכלת", "ללבן", "לית", "לן", "בה"]) ∧
    (ideal 0 false = true ∧ ideal 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 29).take 6 = ["לא", "נצרכא", "אלא", "לטלית", "שכולה", "תכלת"]) ∧
    (ideal 1 true = true ∧ ideal 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkyBlueFirstInAnAllBlueGarment
