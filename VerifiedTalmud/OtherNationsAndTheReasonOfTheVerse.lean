import VerifiedTalmud.Catalog
/-! 68b:6–7. The first flag marks the seven nations, the second a view that expounds the verse’s reason. “For he will turn away your son” includes all who might turn him away. The flags are as before. Only one who expounds the reason applies it beyond the seven nations. ר"ש here is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.OtherNationsAndTheReasonOfTheVerse
open Catalog

def paragraph6 : List String := ["ההוא", "בשבעה", "גוים", "כתיב", "שאר", "אומות", "מנלן", "א\"ק", "כי", "יסיר", "את", "בנך", "לרבות", "כל", "המסירים"]
def paragraph7 : List String := ["הניחא", "לר\"ש", "דדריש", "טעמא", "דקרא", "אלא", "לרבנן", "מ\"ט"]

def words : List String := paragraph6 ++ paragraph7
abbrev betrothalVoid (sevenNations expoundsReason : Bool) : Bool := sevenNations || expoundsReason

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["לר\"ש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["כי", "יסיר", "את", "בנך", "לרבות", "כל", "המסירים"]) ∧
    (betrothalVoid true r = true ∧ betrothalVoid false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["הניחא", "לר\"ש", "דדריש", "טעמא", "דקרא"]) ∧
    (betrothalVoid false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OtherNationsAndTheReasonOfTheVerse
