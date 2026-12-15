import VerifiedTalmud.Catalog
/-! 50a:2–3. The first flag marks a guarantor of a ketuba, the second a kablan (a guarantor the creditor may sue first). Every guarantor of a loan is bound even if the borrower has nothing, and so is a kablan for a ketuba. He did a mitzva and caused her no loss, so even when the husband has property he is not bound. -/
namespace Talmud.GuarantorOfTheKetuba
open Catalog

def paragraph2 : List String := ["והילכתא", "בכולהו", "אע\"ג", "דלית", "ליה", "משתעבד", "בר", "מערב", "דכתובה", "דאע\"ג", "דאית", "ליה", "לא", "משתעבד"]
def paragraph3 : List String := ["מאי", "טעמא", "מצוה", "הוא", "דעבד", "ולא", "מידי", "חסרה"]

def words : List String := paragraph2 ++ paragraph3
abbrev guarantorBound (ketubaGuarantor kablan : Bool) : Bool := !ketubaGuarantor || kablan

theorem textualCase (k : Bool) :
    ((words.drop 0).take 6 = ["והילכתא", "בכולהו", "אע\"ג", "דלית", "ליה", "משתעבד"]) ∧
    (guarantorBound false k = true ∧ guarantorBound true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    ((words.drop 14).take 8 = ["מאי", "טעמא", "מצוה", "הוא", "דעבד", "ולא", "מידי", "חסרה"]) ∧
    (guarantorBound true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuarantorOfTheKetuba
