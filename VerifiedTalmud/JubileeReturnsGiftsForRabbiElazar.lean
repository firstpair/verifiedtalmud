import VerifiedTalmud.Catalog
/-! 52b:10–11. The first flag says the property counts as a gift, the second that it is an inheritance only by rabbinic law. The Torah calls the double portion a gift, and gifts return in the Jubilee. Rabbi Elazar of the mishna is taken to be Rabbi Elazar ben Shammua. The husband inherits his wife only by rabbinic law, so the land returns even though it is not a gift. -/
namespace Talmud.JubileeReturnsGiftsForRabbiElazar
open Catalog

def paragraph10 : List String := ["רבי", "אלעזר", "אומר", "כולם", "חוזרים", "ביובל:", "סבר", "לה", "כרבנן", "דאמרי", "תשובו", "לרבות", "את", "המתנה", "והני", "כולהו", "מתנה", "נינהו", "בכור", "לתת", "לו", "פי", "שנים", "מתנה", "קרייה", "רחמנא"]
def paragraph11 : List String := ["והיורש", "את", "אשתו", "ירושת", "הבעל", "דרבנן", "והמייבם", "את", "אשת", "אחיו", "בכור", "קרייה", "רחמנא"]

def words : List String := paragraph10 ++ paragraph11
abbrev returns (isGift rabbinicInheritance : Bool) : Bool := isGift || rabbinicInheritance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 18).take 8 = ["בכור", "לתת", "לו", "פי", "שנים", "מתנה", "קרייה", "רחמנא"]) ∧
    (returns true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 29).take 3 = ["ירושת", "הבעל", "דרבנן"]) ∧
    (returns g true = true ∧ returns false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.JubileeReturnsGiftsForRabbiElazar
