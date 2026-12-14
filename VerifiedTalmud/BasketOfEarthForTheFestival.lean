import VerifiedTalmud.Catalog
/-! 8a:6–7. The first flag marks earth brought in beforehand; the second any use he needs, covering blood among them. The earth must have been set aside in a corner. The first flag marks bringing it beforehand, the second the corner. Mar Zutra the Elder has no catalog entry. -/
namespace Talmud.BasketOfEarthForTheFestival
open Catalog

def paragraph6 : List String := ["הכניס", "עפר", "לגנתו", "ולחורבתו", "מותר", "לכסות", "בו", "ואמר", "רב", "יהודה", "מכניס", "אדם", "מלא", "קופתו", "עפר", "ועושה", "בה", "כל", "צרכו"]
def paragraph7 : List String := ["דרש", "מר", "זוטרא", "משמיה", "דמר", "זוטרא", "רבה", "והוא", "שייחד", "לו", "קרן", "זוית"]

def words : List String := paragraph6 ++ paragraph7
abbrev fullBasketUsable (broughtBeforehand anyNeed : Bool) := broughtBeforehand && anyNeed
abbrev cornerSetAside (broughtBeforehand corner : Bool) := broughtBeforehand && corner

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «mar-zutra» then decide ((words.drop 19).take 3 = ["דרש", "מר", "זוטרא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 10).take 9 = ["מכניס", "אדם", "מלא", "קופתו", "עפר", "ועושה", "בה", "כל", "צרכו"]) ∧
    (fullBasketUsable true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 26).take 5 = ["והוא", "שייחד", "לו", "קרן", "זוית"]) ∧
    (cornerSetAside true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BasketOfEarthForTheFestival
