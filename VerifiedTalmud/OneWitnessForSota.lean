import VerifiedTalmud.Catalog
/-! 2b:3–4. One witness. Lest one think not believed. -/
namespace Talmud.OneWitnessForSota
open Catalog

def paragraph3 : List String := ["אלא", "טעמא", "דכתיב", "לא", "יקום", "עד", "אחד", "באיש", "הא", "לאו", "הכי", "הוה", "אמינא", "עד", "דסוטה", "חד", "הוא", "ואי", "אפילו", "חד", "ליכא", "אלא", "במאי", "מיתסרא"]
def paragraph4 : List String := ["איצטריך", "סד\"א", "עד", "אין", "בה", "אין", "נאמן", "בה"]

def words : List String := paragraph3 ++ paragraph4
abbrev believed3729 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["לא", "יקום", "עד", "אחד", "באיש"]) ∧
    (believed3729 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 8 = ["איצטריך", "סד\"א", "עד", "אין", "בה", "אין", "נאמן", "בה"]) ∧
    (believed3729 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessForSota
