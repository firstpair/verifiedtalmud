import VerifiedTalmud.Catalog
/-! 22b:2–4. The first flag says the owner placed the water himself, the second that the produce became wet with his knowledge. Produce wetted without either is not susceptible, and gladness discovered after it dried does not reach back. Rav Pappa reads the written “if he places” against the spoken “if it is placed”: water that is placed counts like water he places when it is with his knowledge. So knowledge suffices even when he did not place it, and placing it himself always does. -/
namespace Talmud.DewOnProduceAndItsOwnersKnowledge
open Catalog

def paragraph2 : List String := ["טעמא", "מאי", "לאו", "משום", "דלא", "אמרינן", "כיון", "דאיגלאי", "מילתא", "דהשתא", "ניחא", "ליה", "מעיקרא", "נמי", "ניחא", "ליה", "שאני", "התם", "דכתיב", "כי", "יתן", "עד", "שיתן"]
def paragraph3 : List String := ["אי", "הכי", "רישא", "נמי", "התם", "כדרב", "פפא", "דרב", "פפא", "רמי", "כתיב", "כי", "יתן", "וקרינן", "כי", "יותן", "הא", "כיצד"]
def paragraph4 : List String := ["בעינן", "כי", "יותן", "דומיא", "דכי", "יתן", "מה", "יתן", "לדעת", "אף", "כי", "יותן", "נמי", "לדעת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev susceptible (placedByOwner withKnowledge : Bool) : Bool := placedByOwner || withKnowledge

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 28).take 5 = ["כדרב", "פפא", "דרב", "פפא", "רמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 7 = ["שאני", "התם", "דכתיב", "כי", "יתן", "עד", "שיתן"]) ∧
    (susceptible false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 41).take 9 = ["בעינן", "כי", "יותן", "דומיא", "דכי", "יתן", "מה", "יתן", "לדעת"]) ∧
    (susceptible false true = true ∧ susceptible true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DewOnProduceAndItsOwnersKnowledge
