import VerifiedTalmud.Catalog
/-! 17b:19. With the head inside, measure the body in equal units. A strict majority means more than half the combined measure. The two requirements are cumulative. A tie fails even with the head inside, and a missing head defeats any body count. -/
namespace Talmud.RoomForTheDrinkingCow
open Catalog

def words : List String := ["מותר", "להקריב", "לבאר", "ובלבד", "שתהא", "פרה", "ראשה", "ורובה", "בפנים", "ושותה"]

abbrev room140 (headInside : Bool) (inside outside : Nat) := headInside = true ∧ outside < inside

theorem textualCase (i o : Nat) :
    ((words.drop 0).take 3 = ["מותר", "להקריב", "לבאר"] ∧
     (words.drop 6).take 4 = ["ראשה", "ורובה", "בפנים", "ושותה"]) ∧
    (room140 true i o ↔ i + o < 2 * i) := by
  refine ⟨by decide, ?_⟩
  simp [room140]; omega

theorem consequence (n i o : Nat) :
    ((words.drop 3).take 6 = ["ובלבד", "שתהא", "פרה", "ראשה", "ורובה", "בפנים"]) ∧
    (¬ room140 true n n ∧ ¬ room140 false i o) := by
  refine ⟨by decide, ?_⟩
  simp [room140]

end Talmud.RoomForTheDrinkingCow
