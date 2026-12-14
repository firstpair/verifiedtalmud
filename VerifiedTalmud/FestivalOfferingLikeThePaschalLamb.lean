import VerifiedTalmud.Catalog
/-! 70a:10–11. The flags mark an animal of the flock and a male; the number is its age in years. Like the Paschal lamb it comes from the flock, from males, and in its first year. Ben Teima requires every feature of the Paschal lamb. Ben Teima is not identified here with a catalog entry. -/
namespace Talmud.FestivalOfferingLikeThePaschalLamb
open Catalog

def paragraph10 : List String := ["ת\"ש", "חגיגה", "הבאה", "עם", "הפסח", "הרי", "היא", "כפסח", "באה", "מן", "הצאן", "ואינה", "באה", "מן", "הבקר", "באה", "מן", "הזכרים", "ואינה", "באה", "מן", "הנקבות", "באה", "בת", "שנתה", "ואינה", "באה", "בת", "שתי", "שנים", "ואינה", "נאכלת", "אלא", "ליום", "ולילה", "ואינה", "נאכלת", "אלא", "צלי", "ואינה", "נאכלת", "אלא", "למנויו"]
def paragraph11 : List String := ["מאן", "שמעת", "ליה", "דאית", "ליה", "האי", "סברא", "בן", "תימא", "שמע", "מינה", "כולהו", "מילתא", "בעינן", "ש\"מ"]

def words : List String := paragraph10 ++ paragraph11
abbrev fitAsFestivalOffering (flock male : Bool) (age : Nat) : Bool := flock && male && age ≤ 1

theorem textualCase  :
    ((words.drop 8).take 22 = ["באה", "מן", "הצאן", "ואינה", "באה", "מן", "הבקר", "באה", "מן", "הזכרים", "ואינה", "באה", "מן", "הנקבות", "באה", "בת", "שנתה", "ואינה", "באה", "בת", "שתי", "שנים"]) ∧
    (fitAsFestivalOffering true true 1 = true ∧ fitAsFestivalOffering false true 1 = false ∧ fitAsFestivalOffering true false 1 = false ∧ fitAsFestivalOffering true true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f m : Bool) :
    ((words.drop 52).take 5 = ["שמע", "מינה", "כולהו", "מילתא", "בעינן"]) ∧
    (fitAsFestivalOffering f m 1 = (f && m)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.FestivalOfferingLikeThePaschalLamb
