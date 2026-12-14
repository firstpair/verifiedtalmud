import VerifiedTalmud.Catalog
/-! 76b:6–7. A true flag marks one who indulges in it. A true flag marks one who merits. Rav Kahana, who raises the contrast, is not linked. -/
namespace Talmud.HeadOrPauper
open Catalog

def paragraph6 : List String := ["ואמאי", "קרי", "ליה", "יין", "ואמאי", "קרי", "ליה", "תירוש", "יין", "שמביא", "יללה", "לעולם", "תירוש", "שכל", "המתגרה", "בו", "נעשה", "רש"]
def paragraph7 : List String := ["רב", "כהנא", "רמי", "כתיב", "תירש", "וקרינן", "תירוש", "זכה", "נעשה", "ראש", "לא", "זכה", "נעשה", "רש", "(והיינו", "דרבא", "דרבא)", "רמי", "כתיב", "ישמח", "וקרינן", "ישמח", "זכה", "משמחו", "לא", "זכה", "משממו", "והיינו", "דאמר", "רבא", "חמרא", "וריחני", "פקחין"]

def words : List String := paragraph6 ++ paragraph7
abbrev becomesHead (merits : Bool) := merits
abbrev becomesPoor (indulges : Bool) := indulges

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 46).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["תירוש", "שכל", "המתגרה", "בו", "נעשה", "רש"]) ∧
    (becomesPoor i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["זכה", "נעשה", "ראש", "לא", "זכה", "נעשה", "רש"]) ∧
    (becomesHead m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HeadOrPauper
