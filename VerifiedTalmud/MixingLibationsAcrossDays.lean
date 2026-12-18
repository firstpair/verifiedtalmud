import VerifiedTalmud.Catalog
/-! 89b:1–2. Following the aligned explanation, hold the two days fixed. The first output tests permission in advance and the second tests fitness afterward. Match ratios for the former. For unequal ratios both portions must already have been separately blended. This compares initial permission with retrospective fitness. -/
namespace Talmud.MixingLibationsAcrossDays
open Catalog

def paragraph1 : List String := ["של", "יום", "בשל", "אמש"]
def paragraph2 : List String := ["אבל", "אין", "מערבין", "נסכי", "כבשים", "בנסכי", "פרים", "ואילים", "ואם", "בללן", "אלו", "בפני", "עצמן", "ואלו", "בפני", "עצמן", "ונתערבו", "כשרים", "אם", "עד", "שלא", "בלל", "פסול"]

def words : List String := paragraph1 ++ paragraph2
abbrev mixing1414 (sameRatio preparedA preparedB : Bool) := (sameRatio, sameRatio || (preparedA && preparedB))

theorem textualCase (r a b : Bool) :
    ((words.drop 0).take 4 = ["של", "יום", "בשל", "אמש"] ∧
     (words.drop 4).take 8 = ["אבל", "אין", "מערבין", "נסכי", "כבשים", "בנסכי", "פרים", "ואילים"]) ∧
    ((mixing1414 r a b).1 = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases b <;> decide

theorem consequence (r a b : Bool) :
    ((words.drop 12).take 15 = ["ואם", "בללן", "אלו", "בפני", "עצמן", "ואלו", "בפני", "עצמן", "ונתערבו", "כשרים", "אם", "עד", "שלא", "בלל", "פסול"]) ∧
    (mixing1414 r a b = (false,true) ↔ r = false ∧ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases b <;> decide

end Talmud.MixingLibationsAcrossDays
