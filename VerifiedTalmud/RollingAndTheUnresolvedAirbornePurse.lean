import VerifiedTalmud.Catalog
/-! 12a:5. Use some true for a positive classification and none for the airborne case left unresolved by the comparison. Absence of a ruling is distinct from a ruling that the object does not rest. -/
namespace Talmud.RollingAndTheUnresolvedAirbornePurse
open Catalog

def words : List String := ["אמר", "ליה", "מתגלגל", "קאמרת", "שאני", "מתגלגל", "דכמונח", "דמי:"]

inductive Motion where | rolling | flying deriving DecidableEq
abbrev rests : Motion → Option Bool | .rolling => some true | .flying => none

theorem textualCase (m : Motion) :
    ((words.drop 4).take 4 = ["שאני", "מתגלגל", "דכמונח", "דמי:"]) ∧
    (rests m = some true ↔ m = .rolling) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 2).take 4 = ["מתגלגל", "קאמרת", "שאני", "מתגלגל"]) ∧
    (rests .flying ≠ some false ∧ rests .flying ≠ rests .rolling) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RollingAndTheUnresolvedAirbornePurse
