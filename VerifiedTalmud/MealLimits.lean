import VerifiedTalmud.Catalog

namespace Talmud.MealLimits
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:6:5.
MODELING: Combine the restrictions to the designated final meal and the period from six hours onward as two leniencies, following Yose. Exclude the special calendar cases. The ordinary meal after noon is distinct from the designated one. -/

def limited (p : Person) (main : Prop) (hour : Nat) :=
  (p = «rabbi-yochanan-b-napacha» → main) ∧
  (p = «rav-hoshaya» → 6 ≤ hour)
def both (m : Prop) (h : Nat) :=
  limited «rabbi-yochanan-b-napacha» m h ∧ limited «rav-hoshaya» m h

theorem intersection (m : Prop) (h : Nat) : both m h ↔ m ∧ h≥6 := by
  have ne : «rav-hoshaya» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [both,limited,ne,Ne.symm ne]

theorem crossing (m : Prop) (h k : Nat) :
    (¬both m h ∧ both m (h+k)) ↔ m ∧ h<6 ∧ 6≤h+k := by
  simp only [intersection]
  grind

theorem separate (m : Prop) (h : Nat) :
    (limited «rabbi-yochanan-b-napacha» m h ∧ ¬limited «rav-hoshaya» m h) ↔ m ∧ h<6 := by
  have ne : «rav-hoshaya» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [limited,ne,Ne.symm ne]

end Talmud.MealLimits
