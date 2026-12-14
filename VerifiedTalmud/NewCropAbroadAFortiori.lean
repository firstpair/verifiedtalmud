import VerifiedTalmud.Catalog
/-! 38a:8–10. Count stringencies: the new crop has none of the three (permanent, forbidding benefit, never released), diverse kinds have all three. If the weaker prohibition applies abroad, the stronger does too. Orla is stricter than the new crop in two of the three respects, which is enough for the inference. -/
namespace Talmud.NewCropAbroadAFortiori
open Catalog

def paragraph8 : List String := ["תניא", "ר\"ש", "בן", "יוחי", "אומר", "שלש", "מצות", "נצטוו", "ישראל", "בכניסתן", "לארץ", "ונוהגות", "בין", "בארץ", "בין", "בחוצה", "לארץ"]
def paragraph9 : List String := ["והוא", "הדין", "שינהגו", "ומה", "חדש", "שאין", "איסורו", "איסור", "עולם", "ואין", "איסורו", "איסור", "הנאה", "ויש", "היתר", "לאיסורו", "נוהג", "בין", "בארץ", "בין", "בח\"ל"]
def paragraph10 : List String := ["כלאים", "שאיסורן", "איסור", "עולם", "ואיסורן", "איסור", "הנאה", "ואין", "היתר", "לאיסורן", "אינו", "דין", "שינהגו", "בין", "בארץ", "בין", "בח\"ל", "והוא", "הדין", "לערלה", "בשתים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev followsAFortiori (weakerStringencies strongerStringencies : Nat) (weakerApplies : Bool) : Bool := weakerApplies && decide (weakerStringencies ≤ strongerStringencies)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["בן", "יוחי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 7 = ["ויש", "היתר", "לאיסורו", "נוהג", "בין", "בארץ", "בין"]) ∧
    (followsAFortiori 0 3 w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 55).take 4 = ["והוא", "הדין", "לערלה", "בשתים"]) ∧
    (followsAFortiori 0 2 w = w ∧ followsAFortiori 3 2 true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NewCropAbroadAFortiori
