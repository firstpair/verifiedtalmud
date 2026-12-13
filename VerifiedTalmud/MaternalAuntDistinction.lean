import VerifiedTalmud.Catalog
/-! 98b:1. For the mother’s half sister alone. The second flag distinguishes a shared mother from a shared father. -/
namespace Talmud.MaternalAuntDistinction
open Catalog

def words : List String := ["מן", "האב", "יקיים", "אחות", "האם", "מן", "האם", "יוציא", "מן", "האב", "רבי", "מאיר", "אומר", "יוציא", "וחכמים", "אומרים", "יקיים", "שהיה", "רבי", "מאיר", "אומר", "כל", "ערוה", "שהיא", "משום", "שאר", "האם", "יוציא", "משום", "האב", "יקיים"]

def named (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["רבי", "מאיר", "אומר"]) else
  false
def separate (meir maternalLink : Bool) := meir || maternalLink

theorem dispute (m : Bool) :
    named «rabbi-meir» = true ∧
    (words.drop 3).take 5 = ["אחות", "האם", "מן", "האם", "יוציא"] ∧
    (words.drop 8).take 9 = ["מן", "האב", "רבי", "מאיר", "אומר", "יוציא", "וחכמים", "אומרים", "יקיים"] ∧
    (separate true m ≠ separate false m ↔ m = false) := by
  cases m <;> decide

theorem meir (m : Bool) :
    named «rabbi-meir» = true ∧
    (words.drop 21).take 7 = ["כל", "ערוה", "שהיא", "משום", "שאר", "האם", "יוציא"] ∧
    (separate true m = true) := by
  cases m <;> decide

end Talmud.MaternalAuntDistinction
