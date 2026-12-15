import VerifiedTalmud.Catalog
/-! 111b:14–15. “Men” means no fewer than two, and men, not women or minors. “Saying” teaches that each one needs witnesses and a warning; flags: witnessed, warned. -/
namespace Talmud.SubvertersMustBeMen
open Catalog

def paragraph14 : List String := ["גמ׳", "ת\"ר", "יצאו", "הן", "ולא", "שלוחין", "אנשים", "אין", "אנשים", "פחות", "מב'", "דבר", "אחר", "אנשים", "ולא", "נשים", "אנשים", "ולא", "קטנים"]
def paragraph15 : List String := ["בני", "בליעל", "בנים", "שפרקו", "עול", "שמים", "מצואריהם", "מקרבך", "ולא", "מן", "הספר", "יושבי", "עירם", "ולא", "יושבי", "עיר", "אחרת", "לאמר", "שצריכין", "עדים", "והתראה", "לכל", "אחד", "ואחד"]

def words : List String := paragraph14 ++ paragraph15
abbrev condemned (subverters : Nat) (men : Bool) : Bool := men && decide (subverters ≥ 2)
abbrev eachLiable (witnessed warned : Bool) : Bool := witnessed && warned

theorem textualCase  :
    ((words.drop 6).take 5 = ["אנשים", "אין", "אנשים", "פחות", "מב'"]) ∧
    (condemned 2 true = true ∧ condemned 1 true = false ∧ condemned 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 37).take 6 = ["שצריכין", "עדים", "והתראה", "לכל", "אחד", "ואחד"]) ∧
    (eachLiable a b = (a && b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SubvertersMustBeMen
