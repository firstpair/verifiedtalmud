import VerifiedTalmud.Catalog
/-! 79b:15–16. The flags mark that she fell to him before his injury and that he is injured. Rabbah’s case is one where she fell to him first. The flags mark Abaye’s objection and that the levir is injured. On it the prohibition of the injured should override the levirate commandment. -/
namespace Talmud.InjuredAfterTheLevirateFell
open Catalog

def paragraph15 : List String := ["אלא", "אמר", "רבה", "כגון", "שנפלה", "לו", "ולבסוף", "נפצע"]
def paragraph16 : List String := ["אמר", "ליה", "אביי", "וליתי", "איסור", "פצוע", "ונידחי", "עשה", "דייבום", "מי", "לא", "תנן", "ר\"ג", "אומר", "אם", "מיאנה", "מיאנה"]

def words : List String := paragraph15 ++ paragraph16
abbrev permitted (fellBeforeInjury injured : Bool) : Bool := !injured || fellBeforeInjury
abbrev prohibitionOverrides (abayeView injured : Bool) : Bool := abayeView && injured

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבה", "כגון"]) else
  if p = «abaye» then decide ((words.drop 8).take 4 = ["אמר", "ליה", "אביי", "וליתי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["שנפלה", "לו", "ולבסוף", "נפצע"]) ∧
    (permitted true b = true ∧ permitted false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["וליתי", "איסור", "פצוע", "ונידחי", "עשה", "דייבום"]) ∧
    (prohibitionOverrides true true = true ∧ prohibitionOverrides a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InjuredAfterTheLevirateFell
