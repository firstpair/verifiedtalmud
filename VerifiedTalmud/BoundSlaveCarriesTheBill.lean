import VerifiedTalmud.Catalog
/-! 21a:4–5. She acquires the slave and is divorced by the bill, in the case the Gemara settles on, a bound slave; flags: bound, standing still. A mobile courtyard does not acquire, and what does not acquire when walking does not acquire standing or sitting; the halakha concerns a bound slave. -/
namespace Talmud.BoundSlaveCarriesTheBill
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "כתב", "לה", "גט", "ונתנו", "ביד", "עבדו", "וכתב", "לה", "שטר", "מתנה", "עליו", "קנאתהו", "ומתגרשת", "בו"]
def paragraph5 : List String := ["ואמאי", "חצר", "מהלכת", "היא", "וחצר", "מהלכת", "לא", "קנה", "וכי", "תימא", "בעומד", "והאמר", "רבא", "כל", "שאילו", "מהלך", "לא", "קנה", "עומד", "ויושב", "לא", "קנה", "והלכתא", "בכפות"]

def words : List String := paragraph4 ++ paragraph5
abbrev divorced (slaveBound slaveStanding : Bool) : Bool := slaveBound

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "כתב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["קנאתהו", "ומתגרשת", "בו"]) ∧
    (divorced true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 6 = ["עומד", "ויושב", "לא", "קנה", "והלכתא", "בכפות"]) ∧
    (divorced false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BoundSlaveCarriesTheBill
