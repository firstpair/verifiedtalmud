import VerifiedTalmud.Catalog
/-! 15a:1. Compare the proposed liability for impurity alone with the ensuing baraita for the period before release. This concerns the stated sanction, without treating absence of liability as permission. Retain the shared positive case and exhibit both counterexamples to equality of the rules. The cited teaching is marked as a refutation. -/
namespace Talmud.AfterTheDaysBeforeRelease
open Catalog

def words : List String := ["שאני", "הכא", "דאמר", "רחמנא", "(במדבר", "ו,", "ט)", "וטמא", "ראש", "נזרו", "מי", "שנזרו", "תלוי", "לו", "בראשו", "מיתיבי", "נזיר", "שכלו", "לו", "ימיו", "אסור", "לגלח", "ולשתות", "יין", "ולטמא", "למתים", "ואם", "גילח", "ושתה", "יין", "ונטמא", "למתים", "ה\"ז", "סופג", "את", "הארבעים", "תיובתא:"]
def context14bp9 : List String := ["אמר", "ר'", "יוסי", "ברבי", "חנינא", "נזיר", "שכלו", "לו", "ימיו", "לוקה", "על", "הטומאה", "ואינו", "לוקה", "על", "התגלחת", "ולא", "על", "היין", "מאי", "שנא", "טומאה", "דלקי", "דאמר", "קרא", "(במדבר", "ו,", "ו)", "כל", "ימי", "הזירו", "לה'", "לרבות", "ימים", "שלאחר", "מלאת", "כימים", "שלפני", "מלאת"]
def context14bp10 : List String := ["אי", "הכי", "אתגלחת", "נמי", "ליחייב", "דהא", "אמר", "רחמנא", "(במדבר", "ו,", "ה)", "כל", "ימי", "נדר", "נזרו", "תער", "לא", "יעבור", "על", "ראשו", "לעשות", "ימים", "שלאחר", "מלאת", "כימים", "שלפני", "מלאת", "ותו", "(במדבר", "ו,", "ד)", "כל", "ימי", "נזרו", "מכל", "אשר", "יעשה", "מגפן", "היין", "לעשות", "ימים", "שלאחר", "מלאת", "כימים", "שלפני", "מלאת"]


inductive Breach where
  | impurity | shave | wine
  deriving DecidableEq
def limited (b : Breach) := decide (b = .impurity)
def allThree (_ : Breach) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context14bp9.drop 2).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem challenge (act : Breach) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (context14bp10.drop 0).take 5 = ["אי", "הכי", "אתגלחת", "נמי", "ליחייב"] ∧
     (words.drop 10).take 5 = ["מי", "שנזרו", "תלוי", "לו", "בראשו"]) ∧
    (limited act ≠ allThree act ↔ act = .shave ∨ act = .wine) := by
  refine ⟨by decide, ?_⟩
  cases act <;> decide

theorem refutation :
    ((words.drop 20).take 6 = ["אסור", "לגלח", "ולשתות", "יין", "ולטמא", "למתים"] ∧
     (words.drop 32).take 5 = ["ה\"ז", "סופג", "את", "הארבעים", "תיובתא:"]) ∧
    (limited .impurity = allThree .impurity ∧ limited .shave = false ∧ limited .wine = false ∧ allThree .wine = true ∧ allThree .shave = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterTheDaysBeforeRelease
