import VerifiedTalmud.Catalog
/-! 68a:13–16. Keep the initial multiple and valuations fixed. Under the transposed reading, changing the second assessment from principal to double adds exactly the later value. Compare principal with double for a given second taking. Even with an arbitrary common initial assessment, equal totals require a zero later valuation. -/
namespace Talmud.RavaSecondTakingAmounts
open Catalog

def paragraph13 : List String := ["אמר", "רבא", "ותסברא", "הא", "מתרצתא", "היא", "אלא", "דקתני", "סיפא", "גנב", "וטבח", "ובא", "אחר", "וגנבו", "ראשון", "משלם", "תשלומי", "ארבעה", "וחמשה", "ושני", "אינו", "משלם", "אלא", "קרן", "ומי", "איכא", "למ\"ד", "שינוי", "מעשה", "לא", "קני"]
def paragraph14 : List String := ["אלא", "לעולם", "כולה", "לפני", "יאוש", "ואיפוך", "סיפא", "למציעתא", "ומציעתא", "לסיפא", "ואימא", "הכי", "גנב", "ומכר", "ובא", "אחר", "וגנבו", "הראשון", "משלם", "תשלומי", "ארבעה", "וחמשה", "והשני", "אינו", "משלם", "אלא", "קרן", "דשינוי", "רשות", "בלא", "יאוש", "לא", "קני"]
def paragraph15 : List String := ["גנב", "וטבח", "ובא", "אחר", "וגנבו", "הראשון", "משלם", "תשלומי", "ארבעה", "וחמשה", "והשני", "משלם", "תשלומי", "כפל", "דקנייה", "בשינוי", "מעשה"]
def paragraph16 : List String := ["רב", "פפא", "אמר", "לעולם", "לא", "תיפוך", "סיפא", "ב\"ש", "היא", "דאמרי", "שינוי", "במקומה", "עומד"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def combined (multiple firstValue laterValue : Nat) (doubleLater : Bool) := multiple * firstValue + if doubleLater then 2*laterValue else laterValue

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 82).take 1 = ["פפא"]) else
  false

theorem textualCase (k x y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"] ∧
     (words.drop 43).take 5 = ["גנב", "ומכר", "ובא", "אחר", "וגנבו"] ∧
     (words.drop 9).take 5 = ["גנב", "וטבח", "ובא", "אחר", "וגנבו"]) ∧
    (combined k x y true = combined k x y false + y) := by
  refine ⟨by decide, ?_⟩
  simp [combined] <;> omega

theorem consequence (k x y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 74).take 4 = ["והשני", "משלם", "תשלומי", "כפל"] ∧
     (words.drop 81).take 6 = ["רב", "פפא", "אמר", "לעולם", "לא", "תיפוך"]) ∧
    (combined k x y true = combined k x y false ↔ y = 0) := by
  refine ⟨by decide, ?_⟩
  simp [combined] <;> omega

end Talmud.RavaSecondTakingAmounts
