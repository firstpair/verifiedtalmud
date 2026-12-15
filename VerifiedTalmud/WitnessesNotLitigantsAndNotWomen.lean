import VerifiedTalmud.Catalog
/-! 30a:9–10. The flags mark that the verse names only men and that women also come to court as litigants. A verse naming only men cannot be about litigants when women litigate too, so it speaks of witnesses. “Two” is said here and “two” is said there (Deuteronomy 19:15, of witnesses); the same number in both verses makes the analogy, so here too the verse speaks of witnesses. -/
namespace Talmud.WitnessesNotLitigantsAndNotWomen
open Catalog

def paragraph9 : List String := ["תניא", "אידך", "ועמדו", "שני", "האנשים", "בעדים", "הכתוב", "מדבר", "אתה", "אומר", "בעדים", "או", "אינו", "אלא", "בבעלי", "דינין", "אמרת", "וכי", "אנשים", "באין", "לדין", "נשים", "אין", "באות", "לדין", "ואם", "נפשך", "לומר", "נאמר", "כאן", "שני", "ונאמר", "להלן", "שני", "מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]
def paragraph10 : List String := ["מאי", "אם", "נפשך", "לומר", "וכי", "תימא", "אשה", "לאו", "אורחה", "משום", "(תהלים", "מה,", "יד)", "כל", "כבודה", "בת", "מלך", "פנימה", "נאמר", "כאן", "שני", "ונאמר", "להלן", "שני", "מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]

def words : List String := paragraph9 ++ paragraph10
abbrev versAboutLitigants (onlyMen womenLitigate : Bool) : Bool := !(onlyMen && womenLitigate)
abbrev sameSubject (twoHere twoThere : Nat) : Bool := decide (twoHere = twoThere)

theorem textualCase (m w : Bool) :
    ((words.drop 17).take 8 = ["וכי", "אנשים", "באין", "לדין", "נשים", "אין", "באות", "לדין"]) ∧
    (versAboutLitigants m w = false ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence  :
    ((words.drop 28).take 6 = ["נאמר", "כאן", "שני", "ונאמר", "להלן", "שני"]) ∧
    (sameSubject 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesNotLitigantsAndNotWomen
