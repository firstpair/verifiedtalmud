import VerifiedTalmud.Catalog

namespace Talmud.FieldCooking
open Catalog

/- SOURCE: Jerusalem Maasrot 4:1:1,4–5.
MODELING: Contrast processing grain without the owner's knowledge
with the proposed extension to cooking. The Hebrew contains a
supplement and the English reads the first action as unavoidable.
No decision about that premise is assumed. -/

def heap (teacher : Person) (ownerKnows : Prop) :=
  teacher = «rabbi-yochanan-b-napacha» ∨
    (teacher = «rabbi-shimon-b-lakish» ∧ ownerKnows)

theorem point (k : Prop) :
    (heap «rabbi-yochanan-b-napacha» k ↔ heap «rabbi-shimon-b-lakish» k) ↔ k := by
  simp [heap,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

def extendRule (teacher : Person) (comparable result : Prop) :=
  comparable → (result ↔ heap teacher False)

theorem forcedDifference (c : Prop) :
    (∀ a b, extendRule «rabbi-yochanan-b-napacha» c a →
      extendRule «rabbi-shimon-b-lakish» c b → ¬ (a ↔ b)) ↔ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact h False False (fun p => (n p).elim) (fun p => (n p).elim) Iff.rfl
  · intro c a b x y h
    exact (point False).mp (((x c).symm.trans h).trans (y c))

theorem noAutomaticTransfer (a b : Prop) :
    extendRule «rabbi-yochanan-b-napacha» False a ∧
    extendRule «rabbi-shimon-b-lakish» False b := by
  exact ⟨False.elim,False.elim⟩

theorem secondTrigger (other : Prop) :
    ((heap «rabbi-yochanan-b-napacha» False ∨ other) ↔
      (heap «rabbi-shimon-b-lakish» False ∨ other)) ↔ other := by
  simp [heap,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

end Talmud.FieldCooking
