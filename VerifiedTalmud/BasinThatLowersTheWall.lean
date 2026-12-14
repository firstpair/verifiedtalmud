import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:14–15. It diminishes the wall’s height; the Gemara explains that it is attached to the ground. An object that may be moved on Shabbat does not diminish a wall, unless it is attached. -/
namespace Talmud.BasinThatLowersTheWall
open Catalog

def paragraph14 : List String := ["אמר", "רב", "יחיאל", "כפה", "ספל", "ממעט"]
def paragraph15 : List String := ["ואמאי", "דבר", "הניטל", "בשבת", "הוא", "ודבר", "הניטל", "בשבת", "אינו", "ממעט", "לא", "צריכא", "דחבריה", "בארעא"]

def words : List String := paragraph14 ++ paragraph15
abbrev diminishes (movable attached : Bool) : Bool := !movable || attached

def inPassage (p : Person) : Bool :=
  if p = «rav-yehiel» then decide ((words.drop 1).take 2 = ["רב", "יחיאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehiel» = true ∧
     (words.drop 3).take 3 = ["כפה", "ספל", "ממעט"]) ∧
    (diminishes m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-yehiel» = true ∧
     (words.drop 11).take 5 = ["ודבר", "הניטל", "בשבת", "אינו", "ממעט"]) ∧
    (diminishes true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BasinThatLowersTheWall
