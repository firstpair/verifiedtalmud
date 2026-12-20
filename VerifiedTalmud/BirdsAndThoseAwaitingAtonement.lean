import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:7. Rav Adda son of Rav Yitzḥak cites four purification settings. Classify the listed settings separately from the voluntary donor of the preceding clause. Restrict the model to this list. Separate the adjacent exception from the four cases. On Rav Adda bar Ahava’s account of Reish Lakish, same-day availability removes the proposed need for an exception for the omer. It does not alter the classification of the listed cases. -/
namespace Talmud.BirdsAndThoseAwaitingAtonement
open Catalog

def words : List String := ["ומחוסרי", "כפרה", "(זב", "וזבה", "יולדת", "ומצורע)"]
def context5ap6 : List String := ["מתיב", "רב", "אדא", "בריה", "דרב", "יצחק", "יש", "בעופות", "שאין", "במנחות", "יש", "במנחות", "שאין", "בעופות", "יש", "בעופות", "שהעופות", "באין", "בנדבת", "שנים", "(אבל", "מנחות", "נפש", "כתיבא)"]
def context5ap5 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "קסבר", "ר\"ל", "אין", "מחוסר", "זמן", "לבו", "ביום"]
def context5ap8 : List String := ["והותרו", "מכלל", "איסורן", "בקודש", "משא\"כ", "במנחות"]
def context5ap10 : List String := ["ואם", "איתא", "במנחות", "נמי", "משכחת", "לה", "דהותרו", "מכלל", "איסורן", "בקודש", "ומאי", "ניהו", "מנחת", "העומר"]
def context5ap11 : List String := ["כיון", "דאין", "מחוסר", "זמן", "לבו", "ביום", "לאו", "איסורא", "הוא"]


inductive CaseKind where
  | zav | zava | birth | purification | donor
  deriving DecidableEq
def awaiting (k : CaseKind) := k != .donor
def exceptionNeeded (otherwiseBarred sameDayAllowed : Bool) :=
  otherwiseBarred && !sameDayAllowed

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-rav-yitzhak» then decide ((context5ap6.drop 1).take 5 = ["רב", "אדא", "בריה", "דרב", "יצחק"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context5ap5.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context5ap5.drop 5).take 2 = ["קסבר", "ר\"ל"]) else
  false

theorem list (k : CaseKind) :
    (inPassage «rav-adda-b-rav-yitzhak» = true ∧
     (context5ap6.drop 6).take 4 = ["יש", "בעופות", "שאין", "במנחות"] ∧
     (words.drop 0).take 6 = ["ומחוסרי", "כפרה", "(זב", "וזבה", "יולדת", "ומצורע)"]) ∧
    (awaiting k = true ↔ k = .zav ∨ k = .zava ∨ k = .birth ∨ k = .purification) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem independentGround (b : Bool) :
    (inPassage «rav-adda-b-rav-yitzhak» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context5ap8.drop 0).take 4 = ["והותרו", "מכלל", "איסורן", "בקודש"] ∧
     (context5ap10.drop 10).take 4 = ["ומאי", "ניהו", "מנחת", "העומר"] ∧
     (context5ap11.drop 0).take 9 = ["כיון", "דאין", "מחוסר", "זמן", "לבו", "ביום", "לאו", "איסורא", "הוא"] ∧
     (words.drop 0).take 2 = ["ומחוסרי", "כפרה"]) ∧
    (exceptionNeeded b true = false ∧ (exceptionNeeded b false ≠ exceptionNeeded b true ↔ b = true) ∧ awaiting .birth = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BirdsAndThoseAwaitingAtonement
