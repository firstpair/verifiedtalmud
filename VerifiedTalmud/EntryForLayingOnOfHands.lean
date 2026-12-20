import VerifiedTalmud.Catalog
/-! 33a:7. Against the difficulty reported by Rav Yosef, assume both laying on of hands and immediate slaughter have Torah force. Rav Adda bar Mattana’s first answer adds a safeguard against excess steps. In the alternative account switch which of the two conditions is affirmed. Either singly leaves the proposed conjunction unproved, though the distinction matters to the next objection. -/
namespace Talmud.EntryForLayingOnOfHands
open Catalog

def words : List String := ["מאי", "קסבר", "אי", "קסבר", "סמיכת", "אשם", "מצורע", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "דאורייתא", "ליעול", "ולסמוך", "להדיא", "דרחמנא", "אמר"]
def context33ap6 : List String := ["איכא", "דאמרי", "אמר", "רב", "יוסף", "כל", "הסומך", "ראשו", "ורובו", "מכניס", "מאי", "טעמא", "כל", "כחו", "בעינן", "הלכך", "לא", "אפשר"]
def context33ap8 : List String := ["אמר", "רב", "אדא", "בר", "מתנה", "גזירה", "שמא", "ירבה", "בפסיעות", "איכא", "דאמרי", "אמר", "רב", "אדא", "בר", "מתנה", "סמיכת", "אשם", "מצורע", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "לאו", "דאורייתא"]
def context33ap10 : List String := ["אלא", "איפוך", "סמיכת", "אשם", "מצורע", "לאו", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "דאורייתא"]


def argument (hands immediate : Bool) := hands && immediate

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context33ap6.drop 3).take 2 = ["רב", "יוסף"]) else
  if p = «rav-adda-b-matna» then decide ((context33ap8.drop 1).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  false

theorem twoPremises (h i risk : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (context33ap8.drop 5).take 4 = ["גזירה", "שמא", "ירבה", "בפסיעות"] ∧
     (words.drop 4).take 8 = ["סמיכת", "אשם", "מצורע", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "דאורייתא"]) ∧
    (argument h i ≠ (argument h i && !risk) ↔ h = true ∧ i = true ∧ risk = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> cases risk <;> decide

theorem reverseThePremises (h : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (context33ap10.drop 0).take 2 = ["אלא", "איפוך"] ∧
     (words.drop 12).take 3 = ["ליעול", "ולסמוך", "להדיא"]) ∧
    (argument h (!h) = false ∧ argument (!h) h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EntryForLayingOnOfHands
