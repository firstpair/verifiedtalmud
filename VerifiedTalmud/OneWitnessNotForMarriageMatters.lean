import VerifiedTalmud.Catalog
/-! 3a:4–5. The flag marks an established prohibition. One witness is trusted on ritual prohibitions, such as a piece that may be forbidden or permitted fat. A married woman’s prohibition is established, and a matter of forbidden relations needs at least two witnesses. -/
namespace Talmud.OneWitnessNotForMarriageMatters
open Catalog

def paragraph4 : List String := ["ולרבא", "דאמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו", "ליבעי", "תרי", "מידי", "דהוה", "אקיום", "שטרות", "דעלמא", "עד", "א'", "נאמן", "באיסורין"]
def paragraph5 : List String := ["אימר", "דאמרינן", "עד", "אחד", "נאמן", "באיסורין", "כגון", "חתיכה", "ספק", "של", "חלב", "ספק", "של", "שומן", "דלא", "איתחזק", "איסורא", "אבל", "הכא", "איתחזק", "איסורא", "דאשת", "איש", "הוי", "דבר", "שבערוה", "ואין", "דבר", "שבערוה", "פחות", "מב'"]

def words : List String := paragraph4 ++ paragraph5
abbrev witnessesNeeded (statusEstablished : Bool) : Nat := if statusEstablished then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ולרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["עד", "א'", "נאמן", "באיסורין"]) ∧
    (witnessesNeeded false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 44).take 5 = ["ואין", "דבר", "שבערוה", "פחות", "מב'"]) ∧
    (witnessesNeeded true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessNotForMarriageMatters
