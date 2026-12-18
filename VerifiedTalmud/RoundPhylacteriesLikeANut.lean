import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 24b:18–19. The flags mark square stitching and square diagonals. Rava requires both. The flag marks phylacteries made round like a nut. On Rav Pappa’s reading the mishna speaks only of that shape, so it does not prove the square requirement. -/
namespace Talmud.RoundPhylacteriesLikeANut
open Catalog

def paragraph18 : List String := ["העושה", "תפלתו", "עגולה", "סכנה", "ואין", "בה", "מצוה:", "לימא", "תנינא", "להא", "דתנו", "רבנן", "תפלין", "מרובעות", "הלכה", "למשה", "מסיני", "ואמר", "רבא", "בתפרן", "ובאלכסונן"]
def paragraph19 : List String := ["אמר", "רב", "פפא", "מתניתין", "דעבידא", "כי", "אמגוזא:"]

def words : List String := paragraph18 ++ paragraph19
abbrev squareEnough (seams diagonals : Bool) : Bool := seams && diagonals
abbrev mishnaCovers (p : Person) (sphere : Bool) : Bool := if p = «rav-pappa» then sphere else true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 2 = ["רב", "פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «moses» then decide ((paragraph18.drop 15).take 1 = ["למשה"]) else
  false

theorem textualCase (s d : Bool) :
    (participant «moses» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 4 = ["ואמר", "רבא", "בתפרן", "ובאלכסונן"]) ∧
    (squareEnough s d = true ↔ s = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (b : Bool) :
    (participant «moses» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 4 = ["מתניתין", "דעבידא", "כי", "אמגוזא:"]) ∧
    (mishnaCovers «rav-pappa» b = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RoundPhylacteriesLikeANut
