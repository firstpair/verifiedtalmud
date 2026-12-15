import VerifiedTalmud.Catalog
/-! 3b:1–3. Start with one existing term. A second valid declaration adds time only on the stacking view. Test the joint effect of recognizing intimations and permitting successive terms under the proposed derivation. -/
namespace Talmud.TheTwoInferencesFromLehazir
open Catalog

def paragraph1 : List String := ["שהנזירות", "חל", "על", "הנזירות"]
def paragraph2 : List String := ["ולמ''ד", "דברה", "תורה", "כלשון", "בני", "אדם", "ונזיר", "להזיר", "דריש", "לעשות", "ידות", "נזירות", "כנזירות", "שהנזירות", "חל", "על", "הנזירות", "מנא", "ליה", "הניחא", "אי", "ס''ל", "כמ''ד", "אין", "נזירות", "חל", "על", "נזירות", "אלא", "אי", "ס''ל", "כמ''ד", "נזירות", "חל", "על", "נזירות", "מנא", "ליה"]
def paragraph3 : List String := ["נימא", "קרא", "ליזור", "מאי", "להזיר", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev terms (intimation effective stacks : Bool) : Nat := if stacks && (!intimation || effective) then 2 else 1

theorem textualCase (e : Bool) :
    ((words.drop 0).take 4 = ["שהנזירות", "חל", "על", "הנזירות"] ∧
     (words.drop 13).take 4 = ["לעשות", "ידות", "נזירות", "כנזירות"]) ∧
    (terms true e false = 1 ∧ terms false e true = 2) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e s : Bool) :
    ((words.drop 42).take 8 = ["נימא", "קרא", "ליזור", "מאי", "להזיר", "שמעת", "מינה", "תרתי"]) ∧
    (terms true e s = 2 ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.TheTwoInferencesFromLehazir
