import VerifiedTalmud.Catalog
/-! 26a:4. For the two cross-community cases described, the first field records the mishna’s permission concerning delivery. This models the historical text. The second field records the permission as stated for a Jewish child on the Jewish mother’s premises. -/
namespace Talmud.TheLocationClauseInTheNursingCase
open Catalog

def words : List String := ["מתני׳", "בת", "ישראל", "לא", "תיילד", "את", "העובדת", "כוכבים", "מפני", "שמילדת", "בן", "לעבודת", "כוכבים", "אבל", "עובדת", "כוכבים", "מילדת", "בת", "ישראל", "בת", "ישראל", "לא", "תניק", "בנה", "של", "עובדת", "כוכבים", "אבל", "עובדת", "כוכבי'", "מניקה", "בנה", "של", "ישראל", "ברשותה:"]

abbrev cases284 (jewishRecipient onPremises : Bool) := (jewishRecipient, jewishRecipient && onPremises)

theorem textualCase (j p : Bool) :
    ((words.drop 1).take 7 = ["בת", "ישראל", "לא", "תיילד", "את", "העובדת", "כוכבים"] ∧
     (words.drop 13).take 6 = ["אבל", "עובדת", "כוכבים", "מילדת", "בת", "ישראל"]) ∧
    ((cases284 j p).1 = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

theorem consequence (j p : Bool) :
    ((words.drop 19).take 8 = ["בת", "ישראל", "לא", "תניק", "בנה", "של", "עובדת", "כוכבים"] ∧
     (words.drop 27).take 8 = ["אבל", "עובדת", "כוכבי'", "מניקה", "בנה", "של", "ישראל", "ברשותה:"]) ∧
    (cases284 j p = (true,false) ↔ j = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

end Talmud.TheLocationClauseInTheNursingCase
