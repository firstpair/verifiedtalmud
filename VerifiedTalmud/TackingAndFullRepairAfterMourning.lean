import VerifiedTalmud.Catalog
/-! 22b:16. Count completed days and set aside the immediate exception for this comparison. Apply the stated dignity exception to rough stitches only. -/
namespace Talmud.TackingAndFullRepairAfterMourning
open Catalog

def words : List String := ["על", "כל", "המתים", "כולן", "שולל", "לאחר", "שבעה", "ומאחה", "לאחר", "שלשים", "על", "אביו", "ועל", "אמו", "שולל", "לאחר", "ל'", "ואינו", "מאחה", "לעולם", "והאשה", "שוללתו", "לאלתר", "מפני", "כבודה"]

abbrev tack (parent immediate : Bool) (days : Nat) : Prop := immediate = true ∨ (if parent then 30 else 7) ≤ days
abbrev joinEdges (parent : Bool) (days : Nat) : Prop := parent = false ∧ 30 ≤ days

theorem textualCase (n : Nat) :
    ((words.drop 4).take 6 = ["שולל", "לאחר", "שבעה", "ומאחה", "לאחר", "שלשים"] ∧
     (words.drop 10).take 10 = ["על", "אביו", "ועל", "אמו", "שולל", "לאחר", "ל'", "ואינו", "מאחה", "לעולם"]) ∧
    ((tack false false n ∧ ¬ tack true false n) ↔ 7 ≤ n ∧ n < 30) := by
  refine ⟨by decide, ?_⟩
  simp [tack]

theorem consequence (n : Nat) :
    ((words.drop 17).take 8 = ["ואינו", "מאחה", "לעולם", "והאשה", "שוללתו", "לאלתר", "מפני", "כבודה"]) ∧
    (tack true true n ∧ ¬ joinEdges true n) := by
  refine ⟨by decide, ?_⟩
  simp [tack, joinEdges]

end Talmud.TackingAndFullRepairAfterMourning
