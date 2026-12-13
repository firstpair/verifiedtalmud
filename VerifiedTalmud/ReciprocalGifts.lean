import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalGifts
open Catalog

/- SOURCE: Jerusalem Maaser Sheni 3:1:1–2,4.
MODELING: Only the three formulas in the closing exchange. Availability encodes the local justification, not an independent empirical finding. Zeira's attribution of the wording distinction to Yonatan is separate from the formula dispute. The unqualified name is local to this passage. -/

inductive Terms where | payment | promise | assured
def allows (available : Prop) : Terms → Prop
  | .payment => False
  | .promise => True
  | .assured => available

def dissent (a b : Person) (r : Terms → Prop) :=
  a = «rabbi-yehudah-b-ilai» ∧ b = «rabbi-nehemiyah» ∧ r = allows False

theorem separate {r} (h : dissent «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» r) (x : Terms) :
    allows True x ∧ ¬ r x ↔ x = .assured := by
  rw [h.2.2]
  cases x <;> simp [allows]

theorem promiseOnly {r} (h : dissent «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» r) (x : Terms) :
    (r x ∧ allows True x) ↔ x = .promise := by
  rw [h.2.2]
  cases x <;> simp [allows]


def phrasing (via source : Person) (allowed : Bool → Prop) :=
  via = «rav-zera» ∧ source = «rabbi-yonatan» ∧ allowed true ∧ ¬ allowed false

theorem wordingMatters {allowed} (h : phrasing «rav-zera» «rabbi-yonatan» allowed)
    {X : Type} (data : Bool → X) (same : data true = data false) :
    ¬ ∃ verdict : X → Prop, ∀ b, allowed b ↔ verdict (data b) := by
  rintro ⟨v,e⟩
  have good := (e true).mp h.2.2.1
  rw [same] at good
  exact h.2.2.2 ((e false).mpr good)

end Talmud.ReciprocalGifts
