import VerifiedTalmud.Catalog
/-! 88a:5. The first flag says the signature is turned toward the text, the second that it is on the side. Rav’s side signature was turned toward the text, so it is valid. The function gives who is cited as signing on the side: Rav. -/
namespace Talmud.RavSignsOnTheSide
open Catalog

def words : List String := ["חתמו", "עדים", "בראש", "הדף", "[וכו']:", "איני", "והא", "רב", "חתים", "מן", "הצד", "התם", "בשגגו", "כלפי", "כתב"]

abbrev validSide (facingText onSide : Bool) : Bool := !onSide || facingText
abbrev sideSigner (onSide : Bool) : Option Person := if onSide then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["התם", "בשגגו", "כלפי", "כתב"]) ∧
    (validSide f true = f ∧ validSide f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["והא", "רב", "חתים", "מן", "הצד"]) ∧
    (sideSigner true = some «rav» ∧ sideSigner false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSignsOnTheSide
