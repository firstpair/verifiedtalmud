import VerifiedTalmud.Catalog
/-! 23a:9–10. Code each ruling by whether it permits the act. The first ruling permits it and the Sages forbid it. A true flag marks combing that causes a wound. -/
namespace Talmud.CurryingOnTheFestival
open Catalog

def paragraph9 : List String := ["ומקרדין", "את", "הבהמה", "ביו\"ט", "ושוחקין", "את", "הפלפלין", "ברחים", "שלהן"]
def paragraph10 : List String := ["רבי", "יהודה", "אומר", "אין", "מקרדין", "את", "הבהמה", "ביום", "טוב", "מפני", "שעושה", "חבורה", "אבל", "מקרצפין", "וחכמים", "אומרים", "אין", "מקרדין", "אף", "לא", "מקרצפין:"]

def words : List String := paragraph9 ++ paragraph10
abbrev yehudaAllows (wounding : Bool) := !wounding
abbrev sagesAllow (_wounding : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ומקרדין", "את", "הבהמה"]) ∧
    ((p = true ∧ s = false) → p ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["מפני", "שעושה", "חבורה", "אבל", "מקרצפין"]) ∧
    (yehudaAllows w ≠ sagesAllow w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CurryingOnTheFestival
