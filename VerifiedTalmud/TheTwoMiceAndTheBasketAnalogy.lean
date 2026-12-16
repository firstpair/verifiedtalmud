import VerifiedTalmud.Catalog
/-! 9b:13–14. The pair records presence of the newly transported leaven in the searched and unsearched houses. Either assignment puts it in exactly one house. The proposed analogy assigns ordinary produce to ordinary produce and teruma to teruma. In the house comparison the corresponding assignment keeps new leaven out of the searched house. This models the proposal before its qualification. -/
namespace Talmud.TheTwoMiceAndTheBasketAnalogy
open Catalog

def paragraph13 : List String := ["שני", "ציבורין", "אחד", "של", "מצה", "ואחד", "של", "חמץ", "ולפניהם", "שני", "בתים", "אחד", "בדוק", "ואחד", "שאינו", "בדוק", "ואתו", "שני", "עכברים", "אחד", "שקל", "מצה", "ואחד", "שקל", "חמץ", "ולא", "ידעינן", "הי", "להאי", "עייל", "והי", "להאי", "עייל", "היינו", "שתי", "קופות"]
def paragraph14 : List String := ["דתנן", "שתי", "קופות", "אחת", "של", "חולין", "ואחת", "של", "תרומה", "ולפניהם", "שני", "סאין", "אחד", "של", "חולין", "ואחד", "של", "תרומה", "ונפלו", "אלו", "לתוך", "אלו", "מותרין", "שאני", "אומר", "חולין", "לתוך", "חולין", "נפלו", "ותרומה", "לתוך", "תרומה", "נפלה"]

def words : List String := paragraph13 ++ paragraph14
abbrev destinations127 (crossed : Bool) := (crossed,!crossed)

theorem textualCase (c : Bool) :
    ((words.drop 0).take 8 = ["שני", "ציבורין", "אחד", "של", "מצה", "ואחד", "של", "חמץ"] ∧
     (words.drop 11).take 5 = ["אחד", "בדוק", "ואחד", "שאינו", "בדוק"] ∧
     (words.drop 33).take 3 = ["היינו", "שתי", "קופות"]) ∧
    ((destinations127 c).1 ≠ (destinations127 c).2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 59).take 10 = ["שאני", "אומר", "חולין", "לתוך", "חולין", "נפלו", "ותרומה", "לתוך", "תרומה", "נפלה"]) ∧
    (destinations127 false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoMiceAndTheBasketAnalogy
