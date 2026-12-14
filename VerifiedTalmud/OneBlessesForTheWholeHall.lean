import VerifiedTalmud.Catalog
/-! 53a:23–24. The flag marks Beit Hillel’s view; the number counts those present. On Beit Shammai’s view each blesses for himself. The flags mark Beit Hillel’s view and that many are present. In a multitude of people is the king’s glory, so one blesses for all. -/
namespace Talmud.OneBlessesForTheWholeHall
open Catalog

def paragraph23 : List String := ["ת\"ר", "היו", "יושבין", "בבית", "המדרש", "והביאו", "אור", "לפניהם", "בש\"א", "כל", "אחד", "ואחד", "מברך", "לעצמו", "ובה\"א", "אחד", "מברך", "לכולן", "משום", "שנאמר", "(משלי", "יד,", "כח)", "ברוב", "עם", "הדרת", "מלך"]
def paragraph24 : List String := ["בשלמא", "ב\"ה", "מפרשי", "טעמא", "אלא", "בית", "שמאי", "מאי", "טעמא", "קסברי", "מפני", "בטול", "בית", "המדרש"]

def words : List String := paragraph23 ++ paragraph24
abbrev blessers (hillelView : Bool) (present : Nat) : Nat := if hillelView then 1 else present
abbrev oneForAll (hillelView manyPresent : Bool) : Bool := hillelView && manyPresent

theorem textualCase (n : Nat) :
    ((words.drop 15).take 3 = ["אחד", "מברך", "לכולן"]) ∧
    (blessers true n = 1 ∧ blessers false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [blessers]

theorem consequence (m : Bool) :
    ((words.drop 23).take 4 = ["ברוב", "עם", "הדרת", "מלך"]) ∧
    (oneForAll true true = true ∧ oneForAll false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OneBlessesForTheWholeHall
