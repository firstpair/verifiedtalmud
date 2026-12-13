import VerifiedTalmud.Catalog
/-! 22b:3. The question concerns the scriptural basis named by Hisda, not the historical origin of the rule. -/
namespace Talmud.PropheticText
open Catalog

def clause : List String := ["ערל:", "מנלן", "אמר", "רב", "חסדא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "מדברי", "יחזקאל", "בן", "בוזי", "למדנו", "(יחזקאל", "מד,", "ט)", "כל", "בן", "נכר", "ערל", "לב", "וערל", "בשר", "לא", "יבא", "אל", "מקדשי", "(לשרתני)"]

def citedBy (p : Person) := if p = «rav-chisda» then some «ezekiel» else none
def learnedHere (p q : Person) := citedBy p = some q
theorem contrast : learnedHere «rav-chisda» «ezekiel» ∧ ¬ learnedHere «rav-chisda» «moses» ∧
    clause[8]? = some "משה" ∧ clause[13]? = some "יחזקאל" := by
  have h : «ezekiel» ≠ «moses» := by decide
  simp [learnedHere,citedBy,clause,h]
theorem identify (p : Person) : learnedHere «rav-chisda» p ↔ p = «ezekiel» := by simp [learnedHere,citedBy,eq_comm]

end Talmud.PropheticText
