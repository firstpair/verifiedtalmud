import VerifiedTalmud.Catalog
import VerifiedTalmud.JubileeReturnsGiftsForRabbiElazar
/-! 52b:8, 52b:9. The Sages classify the other cases as inheritances. Contrast the adjacent module’s reading of Rabbi Elazar as Rabbi Elazar ben Shammua. Both include gifts in the return rule, unlike Rabbi Meir, but they can classify the double portion differently. Take an ordinary inheritance share of size s. On the comparison with that share both units remain inherited. If instead the extra part counts as a returning gift, the two allocations differ by exactly one ordinary share. This calculation precedes the later question of redistribution. -/
namespace Talmud.DoublePortionAsInheritance
open Catalog

def paragraph8 : List String := ["והני", "כולהו", "ירושה", "נינהו"]
def paragraph9 : List String := ["בכור", "אמר", "קרא", "לתת", "לו", "פי", "שנים", "מקיש", "חלק", "בכורה", "לחלק", "פשוט", "מה", "חלק", "פשוט", "ירושה", "אף", "חלק", "בכורה", "ירושה:"]
def context52bp5 : List String := ["גמ׳", "מאי", "טעמא", "דרבי", "מאיר", "מכר", "הוא", "דאמר", "רחמנא", "ליהדר", "ביובל", "מתנה", "וירושה", "לא", "והני", "מירושה", "ירושה", "דמתנה", "מתנה", "בכור", "(דברים", "כא,", "יז)", "לתת", "לו", "פי", "שנים", "מתנה", "קרייה", "רחמנא:"]
def context52bp10 : List String := ["רבי", "אלעזר", "אומר", "כולם", "חוזרים", "ביובל:", "סבר", "לה", "כרבנן", "דאמרי", "תשובו", "לרבות", "את", "המתנה", "והני", "כולהו", "מתנה", "נינהו", "בכור", "לתת", "לו", "פי", "שנים", "מתנה", "קרייה", "רחמנא"]
def context52bp7 : List String := ["וחכמים", "אומרים", "מתנה", "כמכר:", "מאי", "טעמייהו", "דרבנן", "(ויקרא", "כה,", "יג)", "תשובו", "לרבות", "את", "המתנה"]
def context52bp3 : List String := ["מתני׳", "ואלו", "שאין", "חוזרין", "ביובל", "הבכורה", "והיורש", "את", "אשתו", "והמייבם", "את", "אשת", "אחיו"]
def words : List String := paragraph8 ++ paragraph9

def returnAsGift (giftsReturn extraGift : Bool) := giftsReturn && extraGift
def kept (extraReturns : Bool) (share : Nat) := share + if extraReturns then 0 else share

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context52bp5.drop 4).take 1 = ["מאיר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context52bp10.drop 0).take 3 = ["רבי", "אלעזר", "אומר"]) else
  false

theorem classification (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context52bp7.drop 10).take 4 = ["תשובו", "לרבות", "את", "המתנה"] ∧
     (words.drop 0).take 4 = ["והני", "כולהו", "ירושה", "נינהו"]) ∧
    (returnAsGift true g = JubileeReturnsGiftsForRabbiElazar.returns g false ∧ (returnAsGift true g ≠ returnAsGift false g ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem twoShares (s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context52bp3.drop 1).take 5 = ["ואלו", "שאין", "חוזרין", "ביובל", "הבכורה"] ∧
     (context52bp5.drop 23).take 7 = ["לתת", "לו", "פי", "שנים", "מתנה", "קרייה", "רחמנא:"] ∧
     (words.drop 11).take 13 = ["מקיש", "חלק", "בכורה", "לחלק", "פשוט", "מה", "חלק", "פשוט", "ירושה", "אף", "חלק", "בכורה", "ירושה:"]) ∧
    (kept false s = 2*s ∧ kept false s - kept true s = s) := by
  refine ⟨by decide, ?_⟩
  simp [kept] <;> omega

end Talmud.DoublePortionAsInheritance
