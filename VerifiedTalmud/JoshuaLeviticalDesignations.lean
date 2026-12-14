import VerifiedTalmud.Catalog
/-! 24b:7. Count the cited passage once among the twenty-four. Additional examples are assumed distinct and different from this one. Below saturation, the remaining count uniquely determines the number of additional passages identified. -/
namespace Talmud.JoshuaLeviticalDesignations
open Catalog

def words : List String := ["והא", "האי", "קרא", "בלוים", "כתיב", "כדר'", "יהושע", "בן", "לוי", "דאמר", "רבי", "יהושע", "בן", "לוי", "בעשרים", "וארבעה", "מקומות", "נקראו", "כהנים", "לוים", "וזה", "אחד", "מהן", "(יחזקאל", "מד,", "טו)", "והכהנים", "הלוים", "בני", "צדוק"]

def remainingExamples (additional : Nat) := 24 - (1 + additional)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 1 = ["יהושע"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 10).take 7 = ["רבי", "יהושע", "בן", "לוי", "בעשרים", "וארבעה", "מקומות"] ∧
     (words.drop 20).take 3 = ["וזה", "אחד", "מהן"]) ∧
    (remainingExamples k = 0 ↔ 23 ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold remainingExamples
  omega

theorem consequence (i j : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 17).take 3 = ["נקראו", "כהנים", "לוים"] ∧
     (words.drop 26).take 4 = ["והכהנים", "הלוים", "בני", "צדוק"]) ∧
    (i ≤ 23 → j ≤ 23 → remainingExamples i = remainingExamples j → i = j) := by
  refine ⟨by decide, ?_⟩
  unfold remainingExamples
  omega

end Talmud.JoshuaLeviticalDesignations
