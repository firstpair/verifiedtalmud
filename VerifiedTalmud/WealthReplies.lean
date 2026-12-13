import VerifiedTalmud.Catalog
/-! 119a:6–7. Read each answer by the first content word after the repeated introductory formula. -/
namespace Talmud.WealthReplies
open Catalog

def first : List String := ["בעא", "מיניה", "רבי", "מר'", "ישמעאל", "ברבי", "יוסי", "עשירים", "שבא\"י", "במה", "הן", "זוכין", "א\"ל", "בשביל", "שמעשרין", "שנאמר", "(דברים", "יד,", "כב)", "עשר", "תעשר", "עשר", "בשביל", "שתתעשר", "שבבבל", "במה", "הן", "זוכין", "א\"ל", "בשביל", "שמכבדין", "את", "התורה"]
def last : List String := ["ושבשאר", "ארצות", "במה", "הן", "זוכין", "א\"ל", "בשביל", "שמכבדין", "את", "השבת"]

def prompts (p q : Person) :=
  if p = «rabi» ∧ q = «rabbi-yishmael-b-yose» then [first[14]?,first[30]?,last[7]?] else []
theorem reading : prompts «rabi» «rabbi-yishmael-b-yose» = [some "שמעשרין",some "שמכבדין",some "שמכבדין"] ∧
    first[32]? = some "התורה" ∧ last[9]? = some "השבת" := by decide
theorem recurring (i j : Nat) (h : i < j) (k : j < 3) :
    (prompts «rabi» «rabbi-yishmael-b-yose»)[i]? = (prompts «rabi» «rabbi-yishmael-b-yose»)[j]? ↔ i = 1 ∧ j = 2 := by
  rw [reading.1]
  have a : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end Talmud.WealthReplies
