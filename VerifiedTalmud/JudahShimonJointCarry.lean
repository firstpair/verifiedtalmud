import VerifiedTalmud.Catalog
/-! 93a:1. Consider just the joint act in the two alternatives in this paragraph. The flag says that one person can perform the entire task. Only a test across both capacity cases identifies the unrestricted exemption within the named pair. -/
namespace Talmud.JudahShimonJointCarry
open Catalog

def words : List String := ["בעיגול", "של", "דבילה", "והוציאו", "לרשות", "הרבים", "בקורה", "והוציאו", "לרה\"ר", "רבי", "יהודה", "אומר", "אם", "לא", "יכול", "אחד", "להוציאו", "והוציאוהו", "שנים", "חייבין", "ואם", "לאו", "פטורין", "ר\"ש", "אומר", "אע\"פ", "שלא", "יכול", "אחד", "להוציאו", "והוציאוהו", "שנים", "פטורים", "לכך", "נאמר", "בעשותה", "יחיד", "שעשאה", "חייב", "שנים", "שעשאוה", "פטורין"]

def liable (p : Person) (alonePossible : Bool) := p = «rabbi-yehudah-b-ilai» ∧ alonePossible = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 8 = ["אם", "לא", "יכול", "אחד", "להוציאו", "והוציאוהו", "שנים", "חייבין"] ∧
     (words.drop 30).take 3 = ["והוציאוהו", "שנים", "פטורים"]) ∧
    ((liable «rabbi-yehudah-b-ilai» a ↔ liable «shimon-bar-yochai» a) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [liable] <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 3 = ["ואם", "לאו", "פטורין"] ∧
     (words.drop 39).take 3 = ["שנים", "שעשאוה", "פטורין"]) ∧
    ((p = «rabbi-yehudah-b-ilai» ∨ p = «shimon-bar-yochai») → ((∀ a, ¬ liable p a) ↔ p = «shimon-bar-yochai»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) <;> simp [liable] <;> decide

end Talmud.JudahShimonJointCarry
