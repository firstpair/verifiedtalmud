import VerifiedTalmud.Catalog
/-! 5a:6–7, 5a:8–9, 5a:14–15. In Rabbi Zeira’s analysis an invalid reception already prevents both readiness for sprinkling and valid completion. The next actor’s status cannot undo it. Separate fitness for sprinkling from actual completion by a qualified person. They can come apart when reception alone is proper. Even when officiants were qualified, already sprinkled blood falls outside the washing requirement. Thus the parallel list of defects need not be exact. -/
namespace Talmud.ReadinessAndBloodOnCloth
open Catalog

def paragraph6 : List String := ["תנן", "ואיזו", "היא", "שלא", "היתה", "לה", "שעת", "הכושר", "לכהנים", "שנשחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "ושקבלו", "פסולין", "וזרקו", "את", "דמה"]
def paragraph7 : List String := ["ה\"ד", "אילימא", "דזרקוהו", "פסולין", "וקבלוהו", "פסולין", "ל\"ל", "עד", "דאיכא", "תרתי"]
def paragraph8 : List String := ["אלא", "לאו", "דקבלוהו", "פסולין", "וזרקוהו", "כשרים", "וקתני", "מועלין", "בו"]
def paragraph9 : List String := ["ש\"מ", "היתר", "זריקה", "שנינו"]
def paragraph14 : List String := ["היכי", "דמי", "אילימא", "דקבלוהו", "פסולין", "וזרקו", "פסולין", "הוא", "דאין", "דמה", "טעון", "כיבוס", "הא", "קבלוהו", "וזרקו", "כשרים", "דמה", "טעון", "כיבוס"]
def paragraph15 : List String := ["קרי", "כאן", "(ויקרא", "ו,", "כ)", "אשר", "יזה", "מדמה", "ולא", "שכבר", "הוזה", "אלא", "לאו", "דוקא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph14 ++ paragraph15
def context5ap2 : List String := ["א\"ר", "זירא", "לא", "דייקא", "מתני'", "דלא", "כחזקיה", "ודלא", "כרבי", "יוחנן"]
def context5ap10 : List String := ["מתקיף", "לה", "רב", "יוסף", "ואי", "ס\"ד", "איכא", "לפלוגי", "הכי", "הא", "דתנן", "התם"]
def context5bp1 : List String := ["ה\"נ", "לאו", "דוקא", "אמר", "רב", "אסי", "אם", "כן", "למה", "לי", "למיתני", "תרתי"]
def fit (receivedProperly sprinkledProperly : Bool) := (receivedProperly,receivedProperly && sprinkledProperly)
def wash (fitToSprinkle already : Bool) := fitToSprinkle && !already
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context5ap2.drop 0).take 2 = ["א\"ר", "זירא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context5ap10.drop 0).take 4 = ["מתקיף", "לה", "רב", "יוסף"]) else
  false

theorem twoDefects (later : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 5 = ["ושקבלו", "פסולין", "וזרקו", "את", "דמה"] ∧
     (words.drop 25).take 4 = ["ל\"ל", "עד", "דאיכא", "תרתי"]) ∧
    (fit false later = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem threshold  :
    (inPassage «rav-zera» = true ∧
     (words.drop 33).take 2 = ["וזרקוהו", "כשרים"] ∧
     (words.drop 39).take 3 = ["היתר", "זריקה", "שנינו"]) ∧
    (fit true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem parallelWashing  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 4 = ["כשרים", "דמה", "טעון", "כיבוס"] ∧
     (words.drop 69).take 3 = ["ולא", "שכבר", "הוזה"]) ∧
    (((context5bp1.drop 0).take 3 = ["ה\"נ", "לאו", "דוקא"]) ∧ (wash true true = false ∧ wash true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadinessAndBloodOnCloth
