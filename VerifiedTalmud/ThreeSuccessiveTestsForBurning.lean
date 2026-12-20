import VerifiedTalmud.Catalog
/-! 27b:11, 27b:12. Restrict attention to the three unburned counterexamples against Rabbi Yehuda. Number the successive requirements eating, benefit and karet. Only carcass falls out when the second is added. The ox as such drops out. Its forbidden fat still meets all three requirements without having to be burned, so the narrowed analogy still has a counterexample. -/
namespace Talmud.ThreeSuccessiveTestsForBurning
open Catalog

def paragraph11 : List String := ["אמרו", "לו", "נבילה", "תוכיח", "שאסורה", "באכילה", "ואינה", "טעונה", "שריפה", "אמר", "להן", "הפרש", "נותר", "אסור", "באכילה", "ובהנאה", "וחמץ", "אסור", "באכילה", "ובהנאה", "מה", "נותר", "טעון", "שריפה", "אף", "חמץ", "טעון", "שריפה"]
def paragraph12 : List String := ["אמרו", "לו", "שור", "הנסקל", "יוכיח", "שאסור", "באכילה", "ובהנאה", "ואינו", "טעון", "שריפה", "אמר", "להן", "הפרש", "נותר", "אסור", "באכילה", "ובהנאה", "וענוש", "כרת", "וחמץ", "אסור", "באכילה", "ובהנאה", "וענוש", "כרת", "מה", "נותר", "בשריפה", "אף", "חמץ", "בשריפה", "אמרו", "לו", "חלבו", "של", "שור", "הנסקל", "יוכיח", "שאסור", "באכילה", "ובהנאה", "וענוש", "כרת", "ואין", "טעון", "שריפה"]
def context27bp10 : List String := ["חזר", "ר'", "יהודה", "ודנו", "דין", "אחר", "נותר", "אסור", "באכילה", "וחמץ", "אסור", "באכילה", "מה", "נותר", "בשריפה", "אף", "חמץ", "בשריפה"]
def words : List String := paragraph11 ++ paragraph12

inductive Countercase where
  | carcass | ox | fat
  deriving DecidableEq
def survives (stage : Nat) : Countercase → Bool
  | .carcass => decide (stage ≤ 1)
  | .ox => decide (stage ≤ 2)
  | .fat => decide (stage ≤ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context27bp10.drop 2).take 4 = ["יהודה", "ודנו", "דין", "אחר"]) else
  false

theorem addBenefit (x : Countercase) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context27bp10.drop 12).take 6 = ["מה", "נותר", "בשריפה", "אף", "חמץ", "בשריפה"] ∧
     (words.drop 2).take 7 = ["נבילה", "תוכיח", "שאסורה", "באכילה", "ואינה", "טעונה", "שריפה"] ∧
     (words.drop 12).take 4 = ["נותר", "אסור", "באכילה", "ובהנאה"]) ∧
    (survives 1 x ≠ survives 2 x ↔ x = .carcass) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem addKaret (x : Countercase) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 3 = ["שור", "הנסקל", "יוכיח"] ∧
     (words.drop 62).take 5 = ["חלבו", "של", "שור", "הנסקל", "יוכיח"]) ∧
    ((survives 2 x ≠ survives 3 x ↔ x = .ox) ∧ (survives 3 x = true ↔ x = .fat)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ThreeSuccessiveTestsForBurning
