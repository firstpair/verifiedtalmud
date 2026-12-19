import VerifiedTalmud.Catalog
/-! 108b:27. Use pre-loss ranks with a unique maximum. Transferring the largest-animal reading reported by Rav Naḥman from Rabba bar Avuh would let the seller tender the fallen house only if it had been best. The reply puts the document holder at the disadvantage in a sale. For the two contractual examples, the outcomes differ exactly when the lost item was below the highest rank. -/
namespace Talmud.WhichHouseFellAfterTheSale
open Catalog

def words : List String := ["מיתיבי", "בית", "בביתי", "אני", "מוכר", "לך", "ונפל", "מראהו", "נפול", "עבד", "בעבדיי", "אני", "מוכר", "לך", "ומת", "מראהו", "מת"]

def context108bp23 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "דאמר", "אחד", "משוורי", "הקדש", "אבל", "אמר", "שור", "בשוורי", "הקדש", "הגדול", "שבהן", "הקדש", "תורא", "בתוראי", "קאמר"]
def context109ap1 : List String := ["ואמאי", "ליחזי", "היידן", "נפל", "היידן", "מת"]
def context109ap2 : List String := ["לוקח", "קא", "אמרת", "שאני", "לוקח", "דיד", "בעל", "השטר", "על", "התחתונה"]
def mayTender (sale : Bool) (lost best : Nat) := sale ∨ lost = best
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context108bp23.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context108bp23.drop 3).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (lost top : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 1).take 8 = ["בית", "בביתי", "אני", "מוכר", "לך", "ונפל", "מראהו", "נפול"]) ∧
    (((context108bp23.drop 16).take 6 = ["שור", "בשוורי", "הקדש", "הגדול", "שבהן", "הקדש"] ∧ (context109ap1.drop 1).take 5 = ["ליחזי", "היידן", "נפל", "היידן", "מת"]) ∧ (lost < top → ¬ mayTender false lost top)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [mayTender] <;> omega

theorem consequence (lost top : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 9).take 8 = ["עבד", "בעבדיי", "אני", "מוכר", "לך", "ומת", "מראהו", "מת"]) ∧
    (((context108bp23.drop 16).take 6 = ["שור", "בשוורי", "הקדש", "הגדול", "שבהן", "הקדש"] ∧ (context109ap1.drop 1).take 5 = ["ליחזי", "היידן", "נפל", "היידן", "מת"] ∧ (context109ap2.drop 3).take 7 = ["שאני", "לוקח", "דיד", "בעל", "השטר", "על", "התחתונה"]) ∧ (lost ≤ top → (mayTender true lost top ∧ ¬ mayTender false lost top ↔ lost < top))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [mayTender] <;> omega

end Talmud.WhichHouseFellAfterTheSale
