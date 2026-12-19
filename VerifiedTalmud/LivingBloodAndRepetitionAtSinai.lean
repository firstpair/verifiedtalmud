import VerifiedTalmud.Catalog
/-! 59a:8–10. Rabbi Ḥanina ben Gamliel takes the clause here to cover blood from the living. The Rabbis assign it to life blood drawn in bloodletting. Compare textual scope without inferring permission from silence. For a command already addressed to the descendants of Noah, encode Rabbi Yosei bar Ḥanina’s allocation in the order Israel, other descendants of Noah. Only the second coordinate changes. -/
namespace Talmud.LivingBloodAndRepetitionAtSinai
open Catalog

def paragraph8 : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(דברים", "יב,", "כג)", "רק", "חזק", "לבלתי", "אכל", "הדם", "כי", "הדם", "הוא", "הנפש", "וגו'", "(רק", "חזק", "לבלתי", "אכל", "הדם", "זה", "אבר", "מן", "החי", "כי", "הדם", "הוא", "הנפש", "זה", "דם", "מן", "החי)"]
def paragraph9 : List String := ["ורבנן", "ההוא", "לדם", "הקזה", "שהנשמה", "יוצאה", "בו", "הוא", "דאתא"]
def paragraph10 : List String := ["למה", "לי", "למיכתב", "לבני", "נח", "ולמה", "לי", "למשני", "בסיני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def context59ap6 : List String := ["ר'", "חנינא", "בן", "גמליאל", "אומר", "אף", "הדם", "מן", "החי:", "ת\"ר", "(בראשית", "ט,", "ד)", "אך", "בשר", "בנפשו", "דמו", "לא", "תאכלו", "זה", "אבר", "מן", "החי", "רבי", "חנינא", "בן", "גמליאל", "אומר", "אף", "הדם", "מן", "החי"]
def context59ap11 : List String := ["כדר'", "יוסי", "בר'", "חנינא", "דא\"ר", "יוסי", "בר'", "חנינא", "כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"]
def context59ap12 : List String := ["לבני", "נח", "ולא", "נשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח", "ואנו", "אין", "לנו", "אלא", "גיד", "הנשה", "ואליבא", "דר'", "יהודה"]
def readBlood (hanina stillAlive lifeFlows : Bool) := if hanina then stillAlive else lifeFlows
def audience (repeated : Bool) := (true, repeated)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((context59ap6.drop 23).take 4 = ["רבי", "חנינא", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context59ap11.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (alive vital : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 26).take 8 = ["כי", "הדם", "הוא", "הנפש", "זה", "דם", "מן", "החי)"] ∧
     (words.drop 34).take 9 = ["ורבנן", "ההוא", "לדם", "הקזה", "שהנשמה", "יוצאה", "בו", "הוא", "דאתא"]) ∧
    (((context59ap6.drop 28).take 4 = ["אף", "הדם", "מן", "החי"]) ∧ (readBlood true alive vital ≠ readBlood false alive vital ↔ alive ≠ vital)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases alive <;> cases vital <;> decide

theorem consequence (repeated : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 43).take 9 = ["למה", "לי", "למיכתב", "לבני", "נח", "ולמה", "לי", "למשני", "בסיני"]) ∧
    (((context59ap11.drop 8).take 10 = ["כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"] ∧ (context59ap12.drop 0).take 10 = ["לבני", "נח", "ולא", "נשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח"]) ∧ ((audience repeated).1 = true ∧ (audience repeated = (true, true) ↔ repeated = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases repeated <;> decide

end Talmud.LivingBloodAndRepetitionAtSinai
