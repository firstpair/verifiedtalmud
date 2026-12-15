import VerifiedTalmud.Catalog
/-! 20b:1–2. The reply proposes that the transmitted rule for birds could exclude ikkur even on the Torah view. Model this as a possibility. Keep the premise fixed while varying extension of the comparison to this particular rule. -/
namespace Talmud.TheCounterproposalAboutBirdsAndIkkur
open Catalog

def paragraph1 : List String := ["אבל", "למ\"ד", "יש", "שחיטה", "לעוף", "מן", "התורה", "יש", "עיקור"]
def paragraph2 : List String := ["אמר", "ליה", "אדרבה", "איפכא", "מסתברא", "למאן", "דאמר", "יש", "שחיטה", "לעוף", "מן", "התורה", "איכא", "למימר", "דהכי", "אגמריה", "דאין", "עיקור", "ואפי'", "למאן", "דאמר", "כבהמה", "לענין", "עיקור", "לא", "ליהוי", "כבהמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev claim79 (torah ikkur : Bool) := !torah || ikkur
abbrev alternative79 (torah ikkur : Bool) := torah && !ikkur

theorem textualCase (t i : Bool) :
    ((words.drop 2).take 7 = ["יש", "שחיטה", "לעוף", "מן", "התורה", "יש", "עיקור"] ∧
     (words.drop 21).take 6 = ["איכא", "למימר", "דהכי", "אגמריה", "דאין", "עיקור"]) ∧
    (claim79 t i = false ↔ alternative79 t i = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 27).take 9 = ["ואפי'", "למאן", "דאמר", "כבהמה", "לענין", "עיקור", "לא", "ליהוי", "כבהמה"]) ∧
    (alternative79 true i = true ↔ claim79 true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheCounterproposalAboutBirdsAndIkkur
