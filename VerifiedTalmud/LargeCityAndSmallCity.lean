import VerifiedTalmud.Catalog
/-! 60b:11. Rava cites the mishna: residents of a large city may walk through the entire small city within their limit. The first flag marks a resident of the large city, the second a small city within the limit. Rava says both rulings are taught in the mishna; its other clause denies the residents of the small city the whole large city, whatever the second flag. -/
namespace Talmud.LargeCityAndSmallCity
open Catalog

def words : List String := ["אמר", "רבא", "תרוייהו", "תננהי", "אנשי", "עיר", "גדולה", "מהלכין", "את", "כל", "עיר", "קטנה"]

abbrev walksAll (residentOfLarge smallWithinLimit : Bool) : Bool := residentOfLarge && smallWithinLimit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["אנשי", "עיר", "גדולה", "מהלכין", "את", "כל", "עיר", "קטנה"]) ∧
    (walksAll true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבא", "תרוייהו", "תננהי"]) ∧
    (walksAll false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LargeCityAndSmallCity
