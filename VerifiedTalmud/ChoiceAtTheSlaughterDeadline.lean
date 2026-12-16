import VerifiedTalmud.Catalog
/-! 87a:3. Times mark when the choice is known and when slaughter occurs. The proposed reading permits a later choice where a prior registration is otherwise required. The reply places the choice at or before the deadline. Both positions on retroactivity then accommodate the example. -/
namespace Talmud.ChoiceAtTheSlaughterDeadline
open Catalog

def words : List String := ["גמ׳", "שמעת", "מינה", "יש", "ברירה", "מאי", "רוצה", "בשעת", "שחיטה"]

abbrev timely788 (choice slaughter : Nat) := choice ≤ slaughter
abbrev compatible788 (retro : Bool) (choice slaughter : Nat) := timely788 choice slaughter ∨ retro = true

theorem textualCase (r : Bool) (c s : Nat) :
    ((words.drop 1).take 4 = ["שמעת", "מינה", "יש", "ברירה"]) ∧
    (s < c → (compatible788 r c s ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  unfold compatible788 timely788
  intro h
  simp [Nat.not_le.mpr h]

theorem consequence (c s : Nat) :
    ((words.drop 5).take 4 = ["מאי", "רוצה", "בשעת", "שחיטה"]) ∧
    (timely788 c s → compatible788 true c s ∧ compatible788 false c s) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨Or.inl h, Or.inl h⟩

end Talmud.ChoiceAtTheSlaughterDeadline
