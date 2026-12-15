import VerifiedTalmud.Catalog
/-! 29a:12–13. First flag: they blow all year at the offerings; second: that blowing is with the same instrument. They blow trumpets, not a shofar, so the reasoning fails. First flag: the group takes part in the Jubilee mitzva, whose shofar is compared with Rosh HaShana’s; second: the baraita teaches its obligation explicitly. Priests and Levites are outside the Jubilee rules of sale, so their Rosh HaShana obligation had to be taught. -/
namespace Talmud.PriestsAndTheShofar
open Catalog

def paragraph12 : List String := ["כהנים", "אצטריכא", "ליה", "ס\"ד", "אמינא", "הואיל", "וכתיב", "(במדבר", "כט,", "א)", "יום", "תרועה", "יהיה", "לכם", "מאן", "דליתיה", "אלא", "בתקיעה", "דחד", "יומא", "הוא", "דמיחייב", "והני", "כהנים", "הואיל", "ואיתנהו", "בתקיעות", "דכל", "השנה", "דכתיב", "(במדבר", "י,", "י)", "ותקעתם", "בחצוצרות", "על", "עולותיכם", "אימא", "לא", "ליחייבו", "קמ\"ל"]
def paragraph13 : List String := ["מי", "דמי", "התם", "חצוצרות", "והכא", "שופר", "אלא", "אצטריך", "סד\"א", "הואיל", "ותנן", "שוה", "היובל", "לר\"ה", "לתקיעה", "ולברכות", "מאן", "דאיתיה", "במצות", "היובל", "איתיה", "במצוה", "דראש", "השנה", "והני", "כהנים", "הואיל", "וליתנהו", "במצוה", "דיובל", "דתנן", "כהנים", "ולוים", "מוכרין", "לעולם", "וגואלין", "לעולם", "אימא", "במצוה", "דראש", "השנה", "לא", "ליחייבו", "קמ\"ל:"]

def words : List String := paragraph12 ++ paragraph13
abbrev wouldExempt (yearRoundBlasts sameInstrument : Bool) : Bool := yearRoundBlasts && sameInstrument
abbrev obligated (inJubileeMitzva taughtExplicitly : Bool) : Bool := inJubileeMitzva || taughtExplicitly

theorem textualCase (s : Bool) :
    ((words.drop 41).take 6 = ["מי", "דמי", "התם", "חצוצרות", "והכא", "שופר"]) ∧
    (wouldExempt true false = false ∧ wouldExempt true true = true ∧ wouldExempt false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    ((words.drop 72).take 6 = ["כהנים", "ולוים", "מוכרין", "לעולם", "וגואלין", "לעולם"]) ∧
    (obligated false true = true ∧ obligated false false = false ∧ obligated true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PriestsAndTheShofar
