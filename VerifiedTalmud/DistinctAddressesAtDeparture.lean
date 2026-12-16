import VerifiedTalmud.Catalog
/-! 45b:7. The first field records acknowledgment directed to God, the second the distinct address to the altar. Acknowledgment is repeated and acclaim replaces praise in the address to the altar. -/
namespace Talmud.DistinctAddressesAtDeparture
open Catalog

def words : List String := ["בשעת", "פטירתן", "מה", "הן", "אומרים", "וכו':", "והא", "קא", "משתתף", "שם", "שמים", "ודבר", "אחר", "ותניא", "כל", "המשתף", "שם", "שמים", "ודבר", "אחר", "נעקר", "מן", "העולם", "שנאמר", "(שמות", "כב,", "יט)", "בלתי", "לה'", "לבדו", "הכי", "קאמר", "ליה", "אנחנו", "מודים", "ולך", "אנו", "משבחין", "ליה", "אנחנו", "מודים", "ולך", "אנו", "מקלסין:"]

abbrev farewell484 (second : Bool) := ("acknowledge",if second then "acclaim" else "praise")

theorem textualCase (s : Bool) :
    ((words.drop 27).take 3 = ["בלתי", "לה'", "לבדו"] ∧
     (words.drop 30).take 8 = ["הכי", "קאמר", "ליה", "אנחנו", "מודים", "ולך", "אנו", "משבחין"]) ∧
    ((farewell484 s).1 ≠ (farewell484 s).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 38).take 6 = ["ליה", "אנחנו", "מודים", "ולך", "אנו", "מקלסין:"]) ∧
    ((farewell484 true).1 = (farewell484 false).1 ∧ (farewell484 true).2 ≠ (farewell484 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistinctAddressesAtDeparture
