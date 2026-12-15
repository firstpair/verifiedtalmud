import VerifiedTalmud.Catalog
/-! 57b:2–3. The first flag marks an adult male, the second that the whole head is shaved. Shmuel sets the mishna in a woman and a minor, who are not bound by the prohibition of rounding. The flags are as before. Since he did not set the case in an adult man, Shmuel holds that shaving the whole head is rounding too. -/
namespace Talmud.RoundingTheWholeHead
open Catalog

def paragraph2 : List String := ["מגלחין", "ומביאין:", "ואמאי", "דילמא", "לאו", "טמאין", "אינון", "וקעביד", "הקפה", "אמר", "שמואל", "באשה", "וקטן"]
def paragraph3 : List String := ["ולוקמא", "בגדול", "והקפת", "כל", "הראש", "לא", "שמה", "הקפה", "מדלא", "מוקים", "לה", "הכי", "שמע", "מינה", "קסבר", "שמואל", "הקפת", "כל", "הראש", "שמה", "הקפה"]

def words : List String := paragraph2 ++ paragraph3
abbrev roundingForbidden (adultMale wholeHead : Bool) : Bool := adultMale

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 3 = ["אמר", "שמואל", "באשה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["אמר", "שמואל", "באשה", "וקטן"]) ∧
    (roundingForbidden false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 7 = ["קסבר", "שמואל", "הקפת", "כל", "הראש", "שמה", "הקפה"]) ∧
    (roundingForbidden true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RoundingTheWholeHead
