import VerifiedTalmud.Catalog
/-! 15b:4, 15b:10–11, 15b:22. Compare the Rabbis’ reading about the written account with Rabbi Yosei HaGelili’s comparison to a scroll. Restrict attention to the two material exclusions, life and food. Encode the plain wording before the dispute. Height has a lower bound in handbreadths. The largest opening has an upper bound in cubits. The two aggregate lengths share their own unit. The comparison introduced here continues with the size of camels and saddles. The stricter reading of Rav Huna son of Rav Yehoshua and the inclusive one of Rav Pappa diverge precisely at equality. Extra clearance would exceed either limit. -/
namespace Talmud.WrittenContentAndCaravanWalls
open Catalog

def paragraph4 : List String := ["ורבנן", "מי", "כתיב", "בספר", "ספר", "כתיב", "לספירות", "דברים", "בעלמא", "הוא", "דאתא"]
def paragraph10 : List String := ["מתני׳", "שיירא", "שחנתה", "בבקעה", "והקיפוה", "כלי", "בהמה", "מטלטלין", "בתוכה", "ובלבד", "שיהא", "גדר", "גבוה", "עשרה", "טפחים", "ולא", "יהו", "פירצות", "יתרות", "על", "הבנין"]
def paragraph11 : List String := ["כל", "פירצה", "שהיא", "כעשר", "אמות", "מותרת", "מפני", "שהיא", "כפתח", "יתר", "מכאן", "אסור:"]
def paragraph22 : List String := ["ת\"ש", "שיירא", "שחנתה", "בבקעה", "והקיפוה", "בגמלין", "באוכפות"]
def context15bp3 : List String := ["מאי", "טעמא", "דרבי", "יוסי", "הגלילי", "דתניא", "(דברים", "כד,", "א)", "ספר", "אין", "לי", "אלא", "ספר", "מניין", "לרבות", "כל", "דבר", "ת\"ל", "(דברים", "כד,", "א)", "וכתב", "לה", "מכל", "מקום", "אם", "כן", "מה", "ת\"ל", "ספר", "לומר", "לך", "מה", "ספר", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל", "אף", "כל", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל"]
def context15bp12 : List String := ["גמ׳", "איתמר", "פרוץ", "כעומד", "רב", "פפא", "אמר", "מותר", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אסור"]
def context16ap1 : List String := ["בעביטין", "בשליפין", "בקנים", "בקולחות", "מטלטלין", "בתוכה", "ובלבד", "שלא", "יהא", "בין", "גמל", "לגמל", "כמלא", "גמל", "ובין", "אוכף", "לאוכף", "כמלא", "אוכף", "ובין", "עביט", "לעביט", "כמלא", "עביט"]
def context16ap2 : List String := ["הכא", "נמי", "כשנכנס", "ויוצא"]
def words : List String := paragraph4 ++ paragraph10 ++ paragraph11 ++ paragraph22

def medium (material live food : Bool) := !material || (!live && !food)
def caravan (height openSpace built largest : Nat) := 10 ≤ height ∧ openSpace ≤ built ∧ largest ≤ 10
def gapAllowed (strictRule : Bool) (gap solid : Nat) := if strictRule then gap < solid else gap ≤ solid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((context15bp3.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rav-pappa» then decide ((context15bp12.drop 4).take 4 = ["רב", "פפא", "אמר", "מותר"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context15bp12.drop 8).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem writing (l f : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 1).take 10 = ["מי", "כתיב", "בספר", "ספר", "כתיב", "לספירות", "דברים", "בעלמא", "הוא", "דאתא"]) ∧
    (medium false l f ≠ medium true l f ↔ l = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem twoTens (h x w : Nat) :
    ((words.drop 20).take 12 = ["ובלבד", "שיהא", "גדר", "גבוה", "עשרה", "טפחים", "ולא", "יהו", "פירצות", "יתרות", "על", "הבנין"] ∧
     (words.drop 32).take 6 = ["כל", "פירצה", "שהיא", "כעשר", "אמות", "מותרת"] ∧
     (words.drop 41).take 3 = ["יתר", "מכאן", "אסור:"]) ∧
    (caravan h x x w ↔ 10 ≤ h ∧ w ≤ 10) := by
  refine ⟨by decide, ?_⟩
  simp [caravan]

theorem camel (g b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context16ap1.drop 6).take 8 = ["ובלבד", "שלא", "יהא", "בין", "גמל", "לגמל", "כמלא", "גמל"] ∧
     (context16ap2.drop 2).take 2 = ["כשנכנס", "ויוצא"] ∧
     (words.drop 48).take 3 = ["והקיפוה", "בגמלין", "באוכפות"]) ∧
    ((gapAllowed false g b ∧ ¬gapAllowed true g b ↔ g = b) ∧ (b < g → ¬gapAllowed false g b)) := by
  refine ⟨by decide, ?_⟩
  simp [gapAllowed] <;> omega

end Talmud.WrittenContentAndCaravanWalls
