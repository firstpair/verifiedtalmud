import VerifiedTalmud.Catalog
/-! 54a:4. Assume the requested outcome is already fixed as in the mishnah’s example. Later discovery does not change the order. The source of the cry is fixed before it is heard. Even a request before arrival follows that event. -/
namespace Talmud.ARequestAboutAnAlreadyFixedEvent
open Catalog

def words : List String := ["והצועק", "לשעבר", "הרי", "זו", "תפלת", "שוא", "היתה", "אשתו", "מעוברת", "ואומר", "יהי", "רצון", "שתלד", "אשתי", "זכר", "הרי", "זו", "תפלת", "שוא", "היה", "בא", "בדרך", "ושמע", "קול", "צוחה", "בעיר", "ואומר", "יהי", "רצון", "שלא", "תהא", "בתוך", "ביתי", "הרי", "זו", "תפלת", "שוא"]

abbrev vain137 (fixed request : Nat) := fixed ≤ request

theorem textualCase (f r discovery : Nat) :
    ((words.drop 0).take 6 = ["והצועק", "לשעבר", "הרי", "זו", "תפלת", "שוא"] ∧
     (words.drop 10).take 5 = ["יהי", "רצון", "שתלד", "אשתי", "זכר"]) ∧
    (f ≤ r → r < discovery → vain137 f r) := by
  refine ⟨by decide, ?_⟩
  unfold vain137; omega

theorem consequence (source hearing request arrival : Nat) :
    ((words.drop 22).take 4 = ["ושמע", "קול", "צוחה", "בעיר"] ∧
     (words.drop 27).take 6 = ["יהי", "רצון", "שלא", "תהא", "בתוך", "ביתי"]) ∧
    (source ≤ hearing → hearing ≤ request → request < arrival → vain137 source request) := by
  refine ⟨by decide, ?_⟩
  unfold vain137; omega

end Talmud.ARequestAboutAnAlreadyFixedEvent
