import VerifiedTalmud.Catalog
/-! 71b:8. For the question of consent alone, take the stated Torah comparison with involuntary divorce as the baseline. With the protective enactment switched off, the two cases agree. On this historical account vulnerability to exploitation motivates an independent restriction. Assume all other requirements for the act are met. -/
namespace Talmud.TheProtectiveBarToDivorce
open Catalog

def words : List String := ["ומה", "טעם", "אמרו", "אינה", "מתגרשת", "שלא", "ינהגו", "בה", "מנהג", "הפקר:"]

def context71bp7 : List String := ["אי", "נמי", "לכדרבי", "יצחק", "דא\"ר", "יצחק", "דבר", "תורה", "שוטה", "מתגרשת", "מידי", "דהוה", "אפיקחת", "בעל", "כרחה"]
def allowed (protect unableToGuard : Bool) := !(protect && unableToGuard)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context71bp7.drop 4).take 2 = ["דא\"ר", "יצחק"]) else
  false

theorem textualCase (vulnerable : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 5 = ["ומה", "טעם", "אמרו", "אינה", "מתגרשת"]) ∧
    (((context71bp7.drop 6).take 9 = ["דבר", "תורה", "שוטה", "מתגרשת", "מידי", "דהוה", "אפיקחת", "בעל", "כרחה"]) ∧ (allowed false vulnerable = allowed false false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases vulnerable <;> decide

theorem consequence (vulnerable : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 5 = ["שלא", "ינהגו", "בה", "מנהג", "הפקר:"]) ∧
    (((context71bp7.drop 6).take 9 = ["דבר", "תורה", "שוטה", "מתגרשת", "מידי", "דהוה", "אפיקחת", "בעל", "כרחה"]) ∧ (allowed true vulnerable ≠ allowed false vulnerable ↔ vulnerable = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases vulnerable <;> decide

end Talmud.TheProtectiveBarToDivorce
