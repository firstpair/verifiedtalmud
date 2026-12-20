import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22b:14, 22b:15, 22b:16. In the report by Ulla compare permission to send with acceptance after sending. The challenge needs failure of acceptance, beyond a prescription to wait. In the Elders’ reply record compliance and after-the-fact acceptance separately. The reading treats the date as prescribed without making it indispensable by this verse. Complete the quotation at the page break. Apply the same nonessential reading to ability to eat, before the next objection from registration. -/
namespace Talmud.SendingAnOfferingWhileImpure
open Catalog

def paragraph14 : List String := ["קסברי", "זקני", "דרום", "טמא", "מת", "[נמי]", "משלח", "קרבנותיו"]
def paragraph15 : List String := ["והכתיב", "(במדבר", "ט,", "י)", "איש", "איש", "כי", "יהיה", "טמא", "ועשה", "פסח", "בחדש", "השני", "וגו'", "למצוה"]
def paragraph16 : List String := ["והא", "כתיב", "(שמות", "יב,", "ד)", "איש"]
def context22bp12 : List String := ["אמר", "עולא", "תקע", "להו", "ר\"ל", "לדרומאי", "וכי", "איזה", "כח", "מרובה", "כח", "מכפרין", "או", "כח", "מתכפרין", "הוי", "אומר", "כח", "מתכפרין"]
def context22bp13 : List String := ["ומה", "במקום", "שנטמאו", "בעלים", "בשרץ", "משלחין", "קרבנותיהן", "כהן", "שנטמא", "בשרץ", "אינו", "מרצה", "מקום", "שנטמאו", "בעלים", "במת", "שאין", "משלחין", "קרבנותיהן", "כהן", "שנטמא", "במת", "אינו", "דין", "שאינו", "מרצה"]
def context23ap1 : List String := ["לפי", "אכלו", "למצוה"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16

def accepted (prescribed onlyIf complied : Bool) := !prescribed || !onlyIf || complied

def inPassage (p : Person) : Bool :=
  if p = «elders-of-the-south» then decide ((words.drop 1).take 2 = ["זקני", "דרום"]) else
  if p = «ulla» then decide ((context22bp12.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context22bp12.drop 4).take 1 = ["ר\"ל"]) else
  false

theorem premiseOfTheChallenge (sent : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context22bp13.drop 16).take 3 = ["שאין", "משלחין", "קרבנותיהן"] ∧
     (words.drop 3).take 5 = ["טמא", "מת", "[נמי]", "משלח", "קרבנותיו"]) ∧
    (accepted true false sent ≠ accepted true true sent ↔ sent = false) := by
  refine ⟨by decide, ?_⟩
  cases sent <;> decide

theorem secondMonth (later : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (words.drop 14).take 7 = ["כי", "יהיה", "טמא", "ועשה", "פסח", "בחדש", "השני"] ∧
     (words.drop 22).take 1 = ["למצוה"]) ∧
    ((accepted true false later = true ∧ later = false) ↔ accepted true true later = false) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem anotherPrescription (canEat : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (context23ap1.drop 0).take 3 = ["לפי", "אכלו", "למצוה"] ∧
     (words.drop 23).take 2 = ["והא", "כתיב"] ∧
     (words.drop 28).take 1 = ["איש"]) ∧
    (accepted true false canEat = true ∧ (accepted true true canEat = true ↔ canEat = true)) := by
  refine ⟨by decide, ?_⟩
  cases canEat <;> decide

end Talmud.SendingAnOfferingWhileImpure
