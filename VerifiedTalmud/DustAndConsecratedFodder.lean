import VerifiedTalmud.Catalog
/-! 13a:1, 13a:7–9, 13a:13. For the three stated combinations assume valid consecration. Current suitability for the altar or maintenance need not be an additional gate. Use Rav Aḥadvoi’s derivations for milk and threshing. A separate private donation supplies food without a right to consume the sacred stock. Ravina’s inference concerns beneficial loose dust. Merely using the field as attached ground fails the detached-material condition. -/
namespace Talmud.DustAndConsecratedFodder
open Catalog

def paragraph1 : List String := ["ולא", "לבדק", "הבית", "לבדק", "הבית", "ולא", "למזבח", "לא", "למזבח", "ולא", "לבדק", "הבית", "מועלין", "בה", "כיצד"]
def paragraph7 : List String := ["ולד", "המעושרת", "לא", "ינוק", "מן", "המעושרת", "ואחרים", "מתנדבים", "כן", "ולד", "המוקדשין", "לא", "ינוק", "מן", "המוקדשין", "ואחרים", "מתנדבים", "כן"]
def paragraph8 : List String := ["הפועלים", "לא", "יאכלו", "מן", "גרוגרות", "הקדש", "וכן", "פרה", "מכרשיני", "הקדש"]
def paragraph9 : List String := ["גמ׳", "קתני", "ולד", "המעושרת", "לא", "ינק", "מן", "המעושרת", "מנהני", "מילי"]
def paragraph13 : List String := ["הדש", "קלעילין", "בשדה", "הקדש", "מעל", "והא", "בתלוש", "בעינן", "אמר", "רבינא", "ש\"מ", "אבקה", "מעלי", "לה"]

def words : List String := paragraph1 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph13
def context12bp11 : List String := ["מתני׳", "כל", "הראוי", "למזבח"]
def context13ap10 : List String := ["אמר", "רב", "אחדבוי", "בר", "אמי", "אתיא", "העברה", "העברה", "מבכור", "מה", "בכור", "מועלין", "בו", "אף", "חלב", "המעושרת", "מועלין", "בו"]
def context13ap12 : List String := ["הפועלין", "לא", "יאכלו", "כו'", "מאי", "טעמא", "אמר", "רב", "אחדבוי", "בר", "אמי", "דאמר", "קרא", "(דברים", "כה,", "ד)", "לא", "תחסום", "שור", "בדישו", "דישו", "שלך", "ולא", "דישו", "של", "הקדש"]
def context13ap13 : List String := ["הדש", "קלעילין", "בשדה", "הקדש", "מעל", "והא", "בתלוש", "בעינן", "אמר", "רבינא", "ש\"מ", "אבקה", "מעלי", "לה"]
def covered (consecrated : Bool) (_altar _repair : Bool) := consecrated
def mayEat (dedicated donated : Bool) := !dedicated || donated
def misuseDust (detached useful : Bool) := detached && useful
def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((context13ap10.drop 0).take 5 = ["אמר", "רב", "אחדבוי", "בר", "אמי"]) else
  if p = «ravina-(i)» then decide ((context13ap13.drop 8).take 2 = ["אמר", "רבינא"]) else
  false

theorem threeCases (a : Bool) :
    ((words.drop 7).take 7 = ["לא", "למזבח", "ולא", "לבדק", "הבית", "מועלין", "בה"]) ∧
    (((context12bp11.drop 0).take 4 = ["מתני׳", "כל", "הראוי", "למזבח"]) ∧ (covered true a false = true ∧ covered true false a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem otherFood  :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 21).take 3 = ["ואחרים", "מתנדבים", "כן"] ∧
     (words.drop 39).take 4 = ["וכן", "פרה", "מכרשיני", "הקדש"] ∧
     (words.drop 51).take 2 = ["מנהני", "מילי"]) ∧
    (((context13ap12.drop 20).take 6 = ["דישו", "שלך", "ולא", "דישו", "של", "הקדש"]) ∧ (mayEat true false = false ∧ mayEat true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem dust  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 58).take 3 = ["והא", "בתלוש", "בעינן"] ∧
     (words.drop 63).take 4 = ["ש\"מ", "אבקה", "מעלי", "לה"]) ∧
    (misuseDust true true = true ∧ misuseDust false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DustAndConsecratedFodder
