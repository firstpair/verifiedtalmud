import VerifiedTalmud.Catalog
/-! 56b:5–6. The baraita: of the two thousand cubits, one thousand are open space and the rest fields and vineyards. Its tradent, written רבי אליעזר ברבי יוסי, is left unnamed, since the catalog does not settle which son of a Rabbi Yosei is meant. Rava reads the verse as surrounding the city with a thousand cubits. For a square city of two thousand cubits the ring of open space covers twelve million square cubits, against thirty-two million for the whole two-thousand-cubit boundary, which is why the Gemara goes on to ask how it can be a quarter. -/
namespace Talmud.OpenSpaceAroundLeviteCities
open Catalog

def paragraph5 : List String := ["תניא", "אמר", "רבי", "אליעזר", "ברבי", "יוסי", "תחום", "ערי", "לוים", "אלפים", "אמה", "צא", "מהן", "אלף", "אמה", "מגרש", "נמצא", "מגרש", "רביע", "והשאר", "שדות", "וכרמים"]
def paragraph6 : List String := ["מנא", "הני", "מילי", "אמר", "רבא", "דאמר", "קרא", "(במדבר", "לה,", "ד)", "מקיר", "העיר", "וחוצה", "אלף", "אמה", "סביב", "אמרה", "תורה", "סבב", "את", "העיר", "באלף", "נמצא", "מגרש", "רביע"]

def words : List String := paragraph5 ++ paragraph6
abbrev fieldsWidth (boundary openSpace : Nat) : Nat := boundary - openSpace
abbrev ringArea (side ring : Nat) : Nat := (side + 2 * ring) * (side + 2 * ring) - side * side

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 4 = ["אמר", "רבא", "דאמר", "קרא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 10 = ["תחום", "ערי", "לוים", "אלפים", "אמה", "צא", "מהן", "אלף", "אמה", "מגרש"]) ∧
    (fieldsWidth 2000 1000 = 1000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["סבב", "את", "העיר", "באלף"]) ∧
    (ringArea 2000 1000 = 12000000 ∧ ringArea 2000 2000 = 32000000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenSpaceAroundLeviteCities
