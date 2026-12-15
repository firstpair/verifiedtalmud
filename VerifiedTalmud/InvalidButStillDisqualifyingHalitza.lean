import VerifiedTalmud.Catalog
/-! 24b:17. Use the two alternatives in Rabbi Elazar’s report. Assume all other requirements are met and track validity first. The second flag records disqualification arising from defective halitza alone. No assertion about the source of other bars is intended. -/
namespace Talmud.InvalidButStillDisqualifyingHalitza
open Catalog

def words : List String := ["במערבא", "אמרי", "משמיה", "דר'", "אלעזר", "שמאל", "ולילה", "פסולות", "ופוסלות"]

abbrev defective (left night : Bool) := left || night
abbrev effects (left night : Bool) := (!defective left night, defective left night)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["דר'", "אלעזר"]) else
  false

theorem textualCase (l n : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 8 = ["במערבא", "אמרי", "משמיה", "דר'", "אלעזר", "שמאל", "ולילה", "פסולות"]) ∧
    ((effects l n).1 = false ↔ l = true ∨ n = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

theorem consequence (l n : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 2 = ["פסולות", "ופוסלות"]) ∧
    ((effects l n).1 = false → (effects l n).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.InvalidButStillDisqualifyingHalitza
