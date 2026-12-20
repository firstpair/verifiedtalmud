import VerifiedTalmud.Catalog
/-! 82a:15. For impurity start from the lesser order. For meat taken out start from the sin-offering in Moses’ exchange with Aaron. Allow transfer only up the order of sanctity. Take an established disqualification such as blood left overnight or spilled. The received rule covers sacred offerings of either order. Compare the result with a transfer limited to the higher order. -/
namespace Talmud.DirectionOfTransferBetweenSanctities
open Catalog

def words : List String := ["בשלמא", "נטמא", "גלי", "רחמנא", "בקדשים", "קלים", "כ\"ש", "בקדשי", "קדשים", "אלא", "יוצא", "אשכחן", "קדשי", "הקדשים", "קדשים", "קלים", "מנלן", "ותו", "הא", "דתניא", "לן", "דמה"]
def context82ap13 : List String := ["דכתיב", "(ויקרא", "י,", "יח)", "הן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "אמר", "לו", "משה", "לאהרן", "מדוע", "לא", "אכלתם", "את", "החטאת", "שמא", "נכנס", "דמה", "לפני", "ולפנים", "אמר", "לו", "לאו"]
def context82ap14 : List String := ["אמר", "לו", "שמא", "חוץ", "למחיצתה", "יצתה", "אמר", "לו", "לאו", "בקודש", "היתה", "אמר", "לו", "אי", "בקודש", "היתה", "והן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "מדוע", "לא", "אכלתם", "אותה", "מכלל", "דאי", "נפקא", "אי", "נמי", "עייל", "דמה", "לפנים", "בת", "שריפה", "היא"]
def context82bp1 : List String := ["נשפך", "דמה", "יצא", "דמה", "חוץ", "לקלעים", "דקיימא", "לן", "בשריפה", "מנלן"]
def context82bp4 : List String := ["אשכחן", "קדשי", "קדשים", "קדשים", "קלים", "מנלן", "אלא", "כל", "פסולו", "בקדש", "בשריפה", "לא", "שנא", "קדשים", "קלים", "ולא", "שנא", "קדשי", "קדשים", "גמרא", "גמירי", "לה", "וחטאת", "דאהרן", "משום", "מעשה", "שהיה", "כך", "היה"]


def inferred (sourceHigh targetHigh : Bool) := !sourceHigh || targetHigh
def viaRule (sacred invalid : Bool) := sacred && invalid

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context82ap13.drop 14).take 1 = ["משה"]) else
  if p = «aaron» then decide ((context82ap13.drop 15).take 1 = ["לאהרן"]) else
  false

theorem asymmetry (h : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (context82ap14.drop 28).take 3 = ["מכלל", "דאי", "נפקא"] ∧
     (words.drop 1).take 8 = ["נטמא", "גלי", "רחמנא", "בקדשים", "קלים", "כ\"ש", "בקדשי", "קדשים"] ∧
     (words.drop 9).take 8 = ["אלא", "יוצא", "אשכחן", "קדשי", "הקדשים", "קדשים", "קלים", "מנלן"]) ∧
    (inferred false h ≠ inferred true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem missingCase (i h : Bool) :
    ((context82bp1.drop 0).take 6 = ["נשפך", "דמה", "יצא", "דמה", "חוץ", "לקלעים"] ∧
     (context82bp4.drop 11).take 11 = ["לא", "שנא", "קדשים", "קלים", "ולא", "שנא", "קדשי", "קדשים", "גמרא", "גמירי", "לה"] ∧
     (words.drop 17).take 5 = ["ותו", "הא", "דתניא", "לן", "דמה"]) ∧
    (viaRule true i ≠ (i && inferred true h) ↔ i = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases h <;> decide

end Talmud.DirectionOfTransferBetweenSanctities
