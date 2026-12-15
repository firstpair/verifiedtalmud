import VerifiedTalmud.Catalog
/-! 50b:6–8. The flag marks a clearly demarcated place; placeSize is its extent in cubits. The baraita, which agrees with Rav, lets him walk the whole place and two thousand cubits beyond it; the example uses a place of four cubits. The arguments are as before. In a place that is not demarcated he has only four cubits, whatever its size; the example uses a place of a hundred cubits. -/
namespace Talmud.ResidenceAtAMarkedPlace
open Catalog

def paragraph6 : List String := ["תניא", "כוותיה", "דרב", "מי", "שבא", "בדרך", "וחשכה", "לו", "והיה", "מכיר", "אילן", "או", "גדר", "ואמר", "שביתתי", "תחתיו", "לא", "אמר", "כלום", "אבל", "אם", "אמר", "שביתתי", "במקום", "פלוני", "מהלך", "עד", "שמגיע", "לאותו", "מקום", "הגיע", "לאותו", "מקום", "מהלך", "את", "כולו", "וחוצה", "לו", "אלפים", "אמה"]
def paragraph7 : List String := ["בד\"א", "במקום", "המסויים", "כגון", "ששבת", "בתל", "שהוא", "גבוה", "י'", "טפחים", "והוא", "מד\"א", "ועד", "בית", "סאתים"]
def paragraph8 : List String := ["וכן", "בקעה", "שהיא", "עמוקה", "י'", "והיא", "מד\"א", "ועד", "בית", "סאתים", "אבל", "במקום", "שאין", "מסויים", "אין", "לו", "אלא", "ד\"א"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev walkArea (marked : Bool) (placeSize : Nat) : Nat := if marked then placeSize + 2000 else 4

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["כוותיה", "דרב", "מי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 33).take 7 = ["מהלך", "את", "כולו", "וחוצה", "לו", "אלפים", "אמה"]) ∧
    (walkArea true 4 = 2004) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 65).take 7 = ["אבל", "במקום", "שאין", "מסויים", "אין", "לו", "אלא"]) ∧
    (walkArea false 100 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidenceAtAMarkedPlace
