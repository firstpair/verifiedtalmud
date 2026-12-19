import VerifiedTalmud.Catalog
/-! 28a:7–8. Under the initial-eligibility rule in the preceding discussion, the sister who fell first may regain eligibility after the obstacle disappears. An undifferentiated demand to divorce leaves this possibility unexplained. In the next Mishnah only the son-in-law can take the unrelated sister. Rav Pappa’s answer at 28a:10 puts her first, making the mother-in-law later and therefore initially ineligible for the other brother. -/
namespace Talmud.SistersInitialEligibilityAndOrder
open Catalog

def paragraph7 : List String := ["היינו", "דקאמר", "ליה", "אחיות", "איני", "יודע", "מי", "שנאן:"]
def paragraph8 : List String := ["תנן", "היתה", "אחת", "מהן", "אסורה", "על", "האחד", "איסור", "ערוה", "אסור", "בה", "ומותר", "באחותה", "והשני", "אסור", "בשתיהן", "ס\"ד", "דנפלה", "חמותו", "תחלה"]

def words : List String := paragraph7 ++ paragraph8
def context28ap2 : List String := ["ולימא", "ליה", "גזירה", "שמא", "ימות", "ואסור", "לבטל", "מצות", "יבמין", "ר'", "יוחנן", "למיתה", "לא", "חייש"]
def context28ap10 : List String := ["א\"ר", "פפא", "כגון", "דנפלה", "הך", "דאינה", "חמותו", "ברישא:"]
def context27bp9 : List String := ["א\"ל", "אחיות", "איני", "יודע", "מי", "שנאן", "ולימא", "ליה", "מאי", "חולצות", "נמי", "דקתני", "חולצת", "חדא", "חולצות", "קתני"]
def context28ap6 : List String := ["אי", "הכי", "היינו", "דקתני", "קדמו", "וכנסו", "יוציאו", "בשלמא", "ראשונה", "אמרינן", "ליה", "מאן", "שריא", "לך", "אלא", "שניה", "אמר", "חבראי", "שניה", "ייבם", "אנא", "ראשונה", "מייבם"]
def restored (initial obstacleGone : Bool) := initial && obstacleGone
def eligible (sonInLaw motherInLaw : Bool) := sonInLaw && !motherInLaw
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context28ap2.drop 9).take 2 = ["ר'", "יוחנן"]) else
  if p = «rav-pappa» then decide ((context28ap10.drop 0).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (first : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["היינו", "דקאמר", "ליה", "אחיות", "איני", "יודע", "מי", "שנאן:"]) ∧
    (((context27bp9.drop 1).take 5 = ["אחיות", "איני", "יודע", "מי", "שנאן"] ∧ (context28ap6.drop 14).take 9 = ["אלא", "שניה", "אמר", "חבראי", "שניה", "ייבם", "אנא", "ראשונה", "מייבם"] ∧ (context28ap10.drop 2).take 6 = ["כגון", "דנפלה", "הך", "דאינה", "חמותו", "ברישא:"]) ∧ (restored first true ≠ restored first false ↔ first = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem consequence (son mother : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 7 = ["אסור", "בה", "ומותר", "באחותה", "והשני", "אסור", "בשתיהן"] ∧
     (words.drop 24).take 4 = ["ס\"ד", "דנפלה", "חמותו", "תחלה"]) ∧
    (((context27bp9.drop 1).take 5 = ["אחיות", "איני", "יודע", "מי", "שנאן"] ∧ (context28ap6.drop 14).take 9 = ["אלא", "שניה", "אמר", "חבראי", "שניה", "ייבם", "אנא", "ראשונה", "מייבם"] ∧ (context28ap10.drop 2).take 6 = ["כגון", "דנפלה", "הך", "דאינה", "חמותו", "ברישא:"]) ∧ ((eligible son mother = true ↔ son = true ∧ mother = false) ∧ restored false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases son <;> cases mother <;> decide

end Talmud.SistersInitialEligibilityAndOrder
