import VerifiedTalmud.Catalog
/-! 22a:11. Use distances traversable by night and by day in one unit. One additional unit exceeds the travel allowance. For the specified testimony, the excess over the night’s range must fit within the daytime range. -/
namespace Talmud.TravelLimitForNewMoonWitnesses
open Catalog

def words : List String := ["ואם", "היתה", "דרך", "רחוקה", "לוקחין", "בידם", "מזונות", "שעל", "מהלך", "לילה", "ויום", "מחללין", "את", "השבת", "ויוצאין", "לעדות", "החדש", "שנאמר", "(ויקרא", "כג,", "לז)", "אלה", "מועדי", "ה'", "אשר", "תקראו", "אותם", "במועדם:"]

abbrev within156 (night day distance : Nat) := distance ≤ night + day

theorem textualCase (n d : Nat) :
    ((words.drop 7).take 7 = ["שעל", "מהלך", "לילה", "ויום", "מחללין", "את", "השבת"]) ∧
    (within156 n d (n+d) ∧ ¬ within156 n d (n+d+1)) := by
  refine ⟨by decide, ?_⟩
  unfold within156
  omega

theorem consequence (n d x : Nat) :
    ((words.drop 14).take 3 = ["ויוצאין", "לעדות", "החדש"] ∧
     (words.drop 24).take 4 = ["אשר", "תקראו", "אותם", "במועדם:"]) ∧
    (within156 n d x ↔ x - n ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold within156
  omega

end Talmud.TravelLimitForNewMoonWitnesses
