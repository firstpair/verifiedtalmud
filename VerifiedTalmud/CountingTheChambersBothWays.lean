import VerifiedTalmud.Catalog
/-! 17b:1, 17b:2, 17b:3. Use Rav Huna son of Rav Yehoshua’s opposite counts. Encode the relevant adjacent room on the reversed approach. The northwest proposal interposes the seals, so only the southwest works. Require a right turn in service alone. Reversing the enumeration tests exactly the difference between the two contexts. The examples distinguish choosing what to offer from choosing what to eat. Test the added scope of allowing first choice in either activity over restricting it to offering alone. -/
namespace Talmud.CountingTheChambersBothWays
open Catalog

def paragraph1 : List String := ["אי", "אמרת", "בשלמא", "במערבית", "דרומית", "הואי", "היינו", "דמתרץ", "לחם", "הפנים", "אלחם", "הפנים", "אלא", "אי", "אמרת", "צפונית", "מערבית", "הואי", "סוף", "סוף", "מאי", "תירוצא", "דלחם", "הפנים", "אלא", "לאו", "שמע", "מינה", "במערבית", "דרומית", "הואי", "שמע", "מינה"]
def paragraph2 : List String := ["והאמר", "מר", "כל", "פינות", "שאתה", "פונה", "לא", "יהיו", "אלא", "דרך", "ימין", "למזרח", "הני", "מילי", "בעבודה", "אבל", "הכא", "חושבנא", "בעלמא", "הוא"]
def paragraph3 : List String := ["שכהן", "גדול", "מקריב", "חלק", "בראש", "ונוטל", "חלק", "בראש", "תנו", "רבנן", "כיצד", "מקריב", "חלק", "בראש", "אומר", "עולה", "זו", "אני", "מקריב", "מנחה", "זו", "אני", "מקריב"]
def context17ap4 : List String := ["ומשנינן", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "מר", "קא", "חשיב", "דרך", "ימין", "ומר", "קא", "חשיב", "דרך", "שמאל"]
def context17ap3 : List String := ["ומסתברא", "דבמערבית", "דרומית", "הואי", "ממאי", "מדרמינן", "לחם", "הפנים", "אלחם", "הפנים"]
def context17bp4 : List String := ["כיצד", "נוטל", "חלק", "בראש", "אומר", "חטאת", "זו", "אני", "אוכל", "אשם", "זה", "אני", "אוכל", "ונוטל", "חלה", "משתי", "חלות", "ארבע", "או", "חמש", "ממעשה", "לחם", "הפנים", "רבי", "אומר", "לעולם", "חמש", "שנאמר", "(ויקרא", "כד,", "ט)", "והיתה", "לאהרן", "ולבניו", "מחצה", "לאהרן", "ומחצה", "לבניו"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def neighbor (southwest : Bool) : String :=
  if southwest then "bread" else "seals"
def admissible (service right : Bool) := !service || right

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((context17ap4.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem diagnosticRoom (sw : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context17ap3.drop 1).take 3 = ["דבמערבית", "דרומית", "הואי"] ∧
     (words.drop 6).take 6 = ["היינו", "דמתרץ", "לחם", "הפנים", "אלחם", "הפנים"]) ∧
    (neighbor sw = "bread" ↔ sw = true) := by
  refine ⟨by decide, ?_⟩
  cases sw <;> decide

theorem turningRight (r : Bool) :
    ((words.drop 45).take 8 = ["הני", "מילי", "בעבודה", "אבל", "הכא", "חושבנא", "בעלמא", "הוא"]) ∧
    (admissible false r ≠ admissible true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem choosingFirst (offer eat : Bool) :
    ((context17bp4.drop 5).take 4 = ["חטאת", "זו", "אני", "אוכל"] ∧
     (words.drop 68).take 8 = ["עולה", "זו", "אני", "מקריב", "מנחה", "זו", "אני", "מקריב"]) ∧
    ((offer || eat) ≠ offer ↔ offer = false ∧ eat = true) := by
  refine ⟨by decide, ?_⟩
  cases offer <;> cases eat <;> decide

end Talmud.CountingTheChambersBothWays
