import VerifiedTalmud.Catalog
/-! 16a:4–5. The flag marks an unspecified vow rather than a vow of thirty days; the number is the day of shaving. The second term begins after the first shaving and runs thirty days. -/
namespace Talmud.ShavingOnTheThirtiethDay
open Catalog

def paragraph4 : List String := ["מתני׳", "מי", "שאמר", "הריני", "נזיר", "מגלח", "יום", "שלשים", "ואחד", "ואם", "גילח", "ליום", "שלשים", "יצא", "הריני", "נזיר", "שלשים", "יום", "אם", "גילח", "ליום", "שלשים", "לא", "יצא"]
def paragraph5 : List String := ["מי", "שנזר", "שתי", "נזירות", "מגלח", "את", "הראשונה", "יום", "שלשים", "ואחד", "ואת", "השניה", "יום", "ששים", "ואחד", "ואם", "גילח", "את", "הראשונה", "יום", "שלשים", "מגלח", "את", "השניה", "יום", "ששים", "ואם", "גילח", "יום", "ששים", "חסר", "אחד", "יצא"]

def words : List String := paragraph4 ++ paragraph5
abbrev firstShaveValid (unspecified : Bool) (day : Nat) : Bool := if unspecified then decide (day ≥ 30) else decide (day ≥ 31)
abbrev secondShave (firstDay : Nat) : Nat := firstDay + 30

theorem textualCase  :
    ((words.drop 9).take 5 = ["ואם", "גילח", "ליום", "שלשים", "יצא"]) ∧
    (firstShaveValid true 30 = true ∧ firstShaveValid false 30 = false ∧ firstShaveValid false 31 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["ואת", "השניה", "יום", "ששים", "ואחד"]) ∧
    (secondShave 31 = 61 ∧ secondShave 30 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavingOnTheThirtiethDay
