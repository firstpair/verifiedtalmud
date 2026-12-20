import VerifiedTalmud.Catalog
/-! 51a:22, 51a:23. For the specific rite considered, slaughter is included even when it is not the customary service of the object in question. The challenge continues with sacrifices outside the sanctuary. Rava distinguishes two readings, each retaining the negative particle while attaching it differently. -/
namespace Talmud.TwoReadingsOfSacrifice
open Catalog

def paragraph22 : List String := ["א\"ר", "אלעזר", "מנין", "לשוחט", "בהמה", "למרקוליס", "שהוא", "חייב", "שנאמר", "(ויקרא", "יז,", "ז)", "ולא", "יזבחו", "עוד", "את", "זבחיהם", "לשעירים", "אם", "אינו", "ענין", "לכדרכה", "דכתיב", "(דברים", "יב,", "ל)", "איכה", "יעבדו", "הגוים", "האלה", "את", "אלהיהם", "תנהו", "ענין", "לשלא", "כדרכה"]
def paragraph23 : List String := ["והא", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא"]
def context51bp8 : List String := ["אמר", "רבא", "קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא", "עוד:"]
def context51bp1 : List String := ["עד", "כאן", "הוא", "מדבר", "בקדשים", "שהקדישן", "בשעת", "איסור", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]
def words : List String := paragraph22 ++ paragraph23

def covered (customary slaughter : Bool) := customary || slaughter
def distinct (x y : List String) := x != y

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rava» then decide ((context51bp8.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem custom (customary sl : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 3 = ["לשוחט", "בהמה", "למרקוליס"] ∧
     (words.drop 18).take 4 = ["אם", "אינו", "ענין", "לכדרכה"] ∧
     (words.drop 32).take 4 = ["תנהו", "ענין", "לשלא", "כדרכה"]) ∧
    (covered customary sl ≠ customary ↔ customary = false ∧ sl = true) := by
  refine ⟨by decide, ?_⟩
  cases customary <;> cases sl <;> decide

theorem additionalUse :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (context51bp1.drop 6).take 3 = ["בשעת", "איסור", "הבמות"] ∧
     (context51bp8.drop 2).take 8 = ["קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא", "עוד:"] ∧
     (words.drop 36).take 4 = ["והא", "להכי", "הוא", "דאתא"] ∧
     (words.drop 40).take 4 = ["האי", "מיבעי", "ליה", "לכדתניא"]) ∧
    (distinct ["ולא","יזבחו"] ["ולא","עוד"] = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfSacrifice
