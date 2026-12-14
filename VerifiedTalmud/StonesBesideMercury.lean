import VerifiedTalmud.Catalog
/-! 50a:3–4. Three stones resemble a small Mercury beside the large one; two do not. Rava emends the teaching from stones that fell to stones that were found; for those the test is whether they are seen with the pile. -/
namespace Talmud.StonesBesideMercury
open Catalog

def paragraph3 : List String := ["רבי", "ישמעאל", "סבר", "עושין", "מרקוליס", "קטן", "בצד", "מרקוליס", "גדול", "שלש", "דדמיין", "למרקוליס", "אסורות", "שתים", "מותרות", "רבנן", "סברי", "אין", "עושין", "מרקוליס", "קטן", "בצד", "מרקוליס", "גדול", "לא", "שנא", "שלש", "ולא", "שנא", "שתים", "נראות", "עמו", "אסורות", "שאין", "נראות", "עמו", "מותרות:"]
def paragraph4 : List String := ["אמר", "מר", "בידוע", "שנשרו", "ממנו", "דברי", "הכל", "אסורות", "ורמינהי", "אבנים", "שנשרו", "מן", "המרקוליס", "נראות", "עמו", "אסורות", "שאין", "נראות", "עמו", "מותרות", "ור'", "ישמעאל", "אומר", "שלש", "אסורות", "שתים", "מותרות", "אמר", "רבא", "לא", "תימא", "שנשרו", "אלא", "אימא", "שנמצאו"]

def words : List String := paragraph3 ++ paragraph4
abbrev ishmaelForbids (stones : Nat) (seenWithIt : Bool) : Bool := decide (3 ≤ stones) || (seenWithIt && false)
abbrev foundForbidden (knownFallen seenWithIt : Bool) := knownFallen || seenWithIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rava» then decide ((words.drop 65).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["שלש", "דדמיין", "למרקוליס", "אסורות", "שתים", "מותרות"]) ∧
    (ishmaelForbids 3 false = true ∧ ishmaelForbids 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 66).take 6 = ["לא", "תימא", "שנשרו", "אלא", "אימא", "שנמצאו"]) ∧
    (foundForbidden false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StonesBesideMercury
