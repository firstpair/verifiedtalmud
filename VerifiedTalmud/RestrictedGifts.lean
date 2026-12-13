import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 5:6:5. Jeremiah asks whether the rule excludes every conditional ban on consecration. The reply singles out evasion at Beth Horon.
MODEL: distinguish exclusion by this objection from positive proof of a valid gift. In 5:6:3 the same discussion gives a distinct argument from Hillel's pupils.
-/
namespace Talmud.RestrictedGifts
open Catalog

def broad (v : Person) (barred : Prop) := v = «rabbi-yirmeyah» ∧ barred
def narrow (barred evasive : Prop) := barred ∧ evasive

theorem gap (b e : Prop) :
    (broad «rabbi-yirmeyah» b ∧ ¬narrow b e) ↔ b ∧ ¬e := by
  simp [broad,narrow]
  grind

theorem unseen {X : Type} (barred evasion : X → Prop) :
    (∀ x, broad «rabbi-yirmeyah» (barred x) ↔ narrow (barred x) (evasion x)) ↔
      (∀ x, barred x → evasion x) := by
  simp [broad,narrow]

def ranking (teacher : Person) (r : Person → Nat) :=
  teacher = «hillel» ∧ r «rabban-yochanan-b-zakkai» < r «rabbi-yonatan-b-uziel»

theorem inference (r : Person → Nat) (q : Person → Prop) (h : ranking «hillel» r)
    (up : ∀ p s, r p ≤ r s → q p → q s) (least : q «rabban-yochanan-b-zakkai») :
    q «rabbi-yonatan-b-uziel» := by
  exact up _ _ (Nat.le_of_lt h.2) least

end Talmud.RestrictedGifts
