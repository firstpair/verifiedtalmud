import VerifiedTalmud.Catalog
/-! 92a:6. Assume equal prices for slaughter and plowing and a buyer who needs a different ox. When the seller cannot repay otherwise, the buyer may have to realize the value of this ox even on Rav’s mistaken-sale view. With repayment available, rescission can move the burden of disposal to the seller. If the sale stands as Shmuel allows, it stays with the buyer. The price itself is held constant. -/
namespace Talmud.CostOfDisposingOfTheOx
open Catalog

def words : List String := ["היכי", "דמי"]

def context92ap2 : List String := ["גמ׳", "איתמר", "המוכר", "שור", "לחבירו", "ונמצא", "נגחן", "רב", "אמר", "הרי", "זה", "מקח", "טעות", "ושמואל", "אמר", "יכול", "לומר", "לו", "לשחיטה", "מכרתיו", "לך"]
def context92ap5 : List String := ["לא", "צריכא", "דאייקר", "בישרא", "וקם", "בדמי", "רדיא", "אי", "הכי", "למאי", "נפקא", "מינה", "נפקא", "מינה", "לטרחא"]
def context92bp1 : List String := ["אי", "דליכא", "לאישתלומי", "מיניה", "ליעכב", "תורא", "בזוזיה", "דאמרי", "אינשי", "מן", "מרי", "רשותיך", "פארי", "אפרע"]
def context92bp2 : List String := ["לא", "צריכא", "דאיכא", "לאישתלומי", "מיניה"]
def buyerResells (void solvent : Bool) := !(void && solvent)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context92ap2.drop 7).take 6 = ["רב", "אמר", "הרי", "זה", "מקח", "טעות"]) else
  if p = «shmuel-(amora)» then decide ((context92ap2.drop 13).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (void : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["היכי", "דמי"]) ∧
    (((context92ap5.drop 12).take 3 = ["נפקא", "מינה", "לטרחא"] ∧ (context92bp1.drop 4).take 3 = ["ליעכב", "תורא", "בזוזיה"]) ∧ (buyerResells void false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases void <;> decide

theorem consequence (solvent : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["היכי", "דמי"]) ∧
    (((context92ap5.drop 12).take 3 = ["נפקא", "מינה", "לטרחא"] ∧ (context92bp2.drop 2).take 3 = ["דאיכא", "לאישתלומי", "מיניה"]) ∧ (buyerResells true solvent ≠ buyerResells false solvent ↔ solvent = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases solvent <;> decide

end Talmud.CostOfDisposingOfTheOx
