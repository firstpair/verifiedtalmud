import VerifiedTalmud.Catalog
/-! 78a:18. Fix the initial prognosis, improvement, subsequent deterioration and death. Compare only the two examples in the mishna. Nehemya treats the intervening improvement as grounds to question attribution. The model states the reported legal outcomes alone. -/
namespace Talmud.TheInterveningRecoveryInNehemyasRuling
open Catalog

def words : List String := ["מתני׳", "המכה", "את", "חבירו", "בין", "באבן", "בין", "באגרוף", "ואמדוהו", "למיתה", "והיקל", "ממה", "שהיה", "ולאחר", "מכאן", "הכביד", "ומת", "חייב", "ר'", "נחמיה", "אומר", "פטור", "שרגלים", "לדבר:"]

abbrev liable (nehemyah _firstExample : Bool) := !nehemyah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 19).take 1 = ["נחמיה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 8).take 10 = ["ואמדוהו", "למיתה", "והיקל", "ממה", "שהיה", "ולאחר", "מכאן", "הכביד", "ומת", "חייב"]) ∧
    (liable false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 19).take 5 = ["נחמיה", "אומר", "פטור", "שרגלים", "לדבר:"]) ∧
    (liable true e ≠ liable false e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheInterveningRecoveryInNehemyasRuling
