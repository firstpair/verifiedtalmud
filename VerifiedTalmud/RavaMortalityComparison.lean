import VerifiedTalmud.Catalog
/-! 63b:12. Represent the sequence feared in the response. Continued life alone does not imply the two later events. Compare the two possibilities solely for the sequence described in this interpretation of Jeremiah. -/
namespace Talmud.RavaMortalityComparison
open Catalog

def words : List String := ["א\"ל", "רבא", "לרבה", "בר", "מארי", "כתיב", "(ירמיהו", "ח,", "ב)", "לא", "יאספו", "ולא", "יקברו", "לדומן", "על", "פני", "האדמה", "יהיו", "וכתיב", "(ירמיהו", "ח,", "ג)", "ונבחר", "מות", "מחיים", "אמר", "ליה", "נבחר", "מות", "לרשעים", "שלא", "יחיו", "בעולם", "הזה", "ויחטאו", "ויפלו", "בגיהנם"]

abbrev fearedOutcome (survive furtherSin judgment : Bool) := survive && furtherSin && judgment

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s j : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["רבא", "לרבה", "בר", "מארי"] ∧
     (words.drop 30).take 7 = ["שלא", "יחיו", "בעולם", "הזה", "ויחטאו", "ויפלו", "בגיהנם"]) ∧
    (fearedOutcome true s j = false ↔ s = false ∨ j = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

theorem consequence (s j : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["ונבחר", "מות", "מחיים"] ∧
     (words.drop 27).take 3 = ["נבחר", "מות", "לרשעים"]) ∧
    (fearedOutcome true s j ≠ fearedOutcome false s j ↔ s = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.RavaMortalityComparison
