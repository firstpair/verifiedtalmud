import VerifiedTalmud.Catalog
/-! 57b:13. Count the limit in thirds of a cubit. Let w be its width in thirds of a cubit, which Rav Safra says is more than the limit. -/
namespace Talmud.TigrisBetweenTheCities
open Catalog

def words : List String := ["א\"ל", "רב", "ספרא", "לרבא", "הרי", "בני", "אקיסטפון", "דמשחינן", "להו", "תחומא", "מהאי", "גיסא", "דארדשיר", "ובני", "(תחומא)", "דארדשיר", "משחינן", "להו", "תחומא", "מהאי", "גיסא", "דאקיסטפון", "הא", "איכא", "דגלת", "דמפסקא", "יתר", "ממאה", "וארבעים", "ואחת", "ושליש"]

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 1).take 3 = ["רב", "ספרא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (whole : Nat) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 4 = ["ממאה", "וארבעים", "ואחת", "ושליש"]) ∧
    (whole = 141 → 3 * whole + 1 = 424) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (limit w : Nat) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["הא", "איכא", "דגלת", "דמפסקא", "יתר"]) ∧
    (limit = 424 → limit < w → ¬ (w ≤ limit)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TigrisBetweenTheCities
