import VerifiedTalmud.Catalog
/-! 15b:26. Restrict the contrast to curses and commands in the proposed analogy. True marks a command. Compare inclusion with the hypothetical omission of commands. The two categories are an abstraction of the analogy. -/
namespace Talmud.WritingTheCommandsAsWell
open Catalog

def words : List String := ["אצטריך", "סד\"א", "נילף", "כתיבה", "כתיבה", "מהתם", "מה", "התם", "אלות", "אין", "צואות", "לא", "אף", "הכא", "נמי", "צואות", "לא", "כתב", "רחמנא", "וכתבתם", "אפי'", "צואות:"]

abbrev copied (inclusive command : Bool) := inclusive || !command

theorem textualCase (c : Bool) :
    ((words.drop 2).take 10 = ["נילף", "כתיבה", "כתיבה", "מהתם", "מה", "התם", "אלות", "אין", "צואות", "לא"]) ∧
    (copied false c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 12).take 10 = ["אף", "הכא", "נמי", "צואות", "לא", "כתב", "רחמנא", "וכתבתם", "אפי'", "צואות:"]) ∧
    (copied true c ≠ copied false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WritingTheCommandsAsWell
