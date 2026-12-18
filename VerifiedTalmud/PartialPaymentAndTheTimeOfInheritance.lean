import VerifiedTalmud.Catalog
/-! 72a:2–3. Rava questions Rav Nahman in the exchange beginning at 71b:13. Assume an otherwise prohibited act. The share flag records a positive interest upon inheritance. Rav Nahman distinguishes the character of the act from divisibility of payment. Hold the remaining conditions fixed and compare a payment test alone with both tests. -/
namespace Talmud.PartialPaymentAndTheTimeOfInheritance
open Catalog

def paragraph2 : List String := ["ואלא", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph3 : List String := ["א\"ל", "רישא", "קרינא", "ביה", "וטבחו", "כולו", "באיסורא", "סיפא", "לא", "קרינא", "ביה", "וטבחו", "כולו", "באיסורא:"]

def words : List String := paragraph2 ++ paragraph3
def context71bp13 : List String := ["גנב", "משל", "אביו", "וטבח", "ומכר", "וכו':", "בעא", "מיניה", "רבא", "מרב", "נחמן", "גנב", "שור", "של", "שני", "שותפין", "וטבחו", "והודה", "לאחד", "מהן", "מהו"]
abbrev whole1988 (inherited share : Bool) := !(inherited && share)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context71bp13.drop 8).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context71bp13.drop 9).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["ואלא", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]) ∧
    (whole1988 false s ≠ whole1988 true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p i s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 13 = ["רישא", "קרינא", "ביה", "וטבחו", "כולו", "באיסורא", "סיפא", "לא", "קרינא", "ביה", "וטבחו", "כולו", "באיסורא:"]) ∧
    (p ≠ (p && whole1988 i s) ↔ p = true ∧ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> cases s <;> decide

end Talmud.PartialPaymentAndTheTimeOfInheritance
