import VerifiedTalmud.Catalog
/-! 63b:17. Track a further bill during the husband’s lifetime and halitza after death if no effective further bill was given. Assume the other conditions for halitza. Use the explanation of Rav Yitzhak bar Shmuel bar Marta’s ruling, holding the original uncertainty fixed. -/
namespace Talmud.AlternativeRemediesForUncertainReceipt
open Catalog

def words : List String := ["הוה", "עובדא", "ואצרכה", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "גט", "וחליצה", "תרתי", "גט", "מחיים", "וחליצה", "לאחר", "מיתה"]

abbrev required (alive secondBill : Bool) := (alive && !secondBill, !alive && !secondBill)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 3).take 6 = ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     (words.drop 9).take 8 = ["גט", "וחליצה", "תרתי", "גט", "מחיים", "וחליצה", "לאחר", "מיתה"]) ∧
    (required a b ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     (words.drop 12).take 5 = ["גט", "מחיים", "וחליצה", "לאחר", "מיתה"]) ∧
    ((required false b).2 = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AlternativeRemediesForUncertainReceipt
