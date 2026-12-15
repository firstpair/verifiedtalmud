import VerifiedTalmud.Catalog
/-! 8b:2–3. The first flag marks a mitzva about the Temple and its sacred food, the second a positive rather than a negative mitzva. The court brings no bull for a ruling on either kind. The flags are as before. For the positive mitzva of separating from her and the prohibition of coming to her, the court is liable. -/
namespace Talmud.TempleAndMenstruantMitzvotForTheCourt
open Catalog

def paragraph2 : List String := ["מתני׳", "אין", "חייבין", "על", "עשה", "ועל", "לא", "תעשה", "שבמקדש", "ואין", "מביאין", "אשם", "תלוי", "על", "עשה", "ועל", "לא", "תעשה", "שבמקדש"]
def paragraph3 : List String := ["אבל", "חייבין", "על", "עשה", "ועל", "לא", "תעשה", "שבנדה", "ומביאים", "אשם", "תלוי", "על", "עשה", "ועל", "לא", "תעשה", "שבנדה", "איזו", "היא", "מצות", "עשה", "שבנדה", "פרוש", "מן", "הנדה", "ומצות", "לא", "תעשה", "אל", "תבא", "על", "הנדה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev courtLiable (temple _positive : Bool) : Bool := !temple

theorem textualCase (p : Bool) :
    ((words.drop 1).take 8 = ["אין", "חייבין", "על", "עשה", "ועל", "לא", "תעשה", "שבמקדש"]) ∧
    (courtLiable true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 19).take 8 = ["אבל", "חייבין", "על", "עשה", "ועל", "לא", "תעשה", "שבנדה"]) ∧
    (courtLiable false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TempleAndMenstruantMitzvotForTheCourt
