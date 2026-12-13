import VerifiedTalmud.Catalog

namespace Talmud.OliveReach
open Catalog

/- SOURCE: Jerusalem Talmud Peah 5:2:3.
MODELING: Compare Chiyya the Great’s exception reported by Hoshaiah with Yohanan’s rule. Restrict to olives passed over and forgotten. Measure reach and distance in the same integral units, with equality reachable. No converse outside the stated exception. -/

def excluded (p : Person) (reach distance : Nat) :=
  p = «rabbi-chiyya» ∧ distance ≤ reach
def forgotten (p : Person) (passed missed : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ passed ∧ missed

theorem overlap (a b : Prop) (r d : Nat) :
    (excluded «rabbi-chiyya» r d ∧ forgotten «rabbi-yochanan-b-napacha» a b) ↔
    a ∧ b ∧ d ≤ r := by
  unfold excluded forgotten
  grind

theorem movement (r d k : Nat) :
    (excluded «rabbi-chiyya» r d ∧ ¬excluded «rabbi-chiyya» r (d+k)) ↔
    d ≤ r ∧ r-d < k := by
  simp [excluded]
  omega

theorem uniform (r a b : Nat) (h : a≤b) :
    (∀ d, a≤d → d≤b → excluded «rabbi-chiyya» r d) ↔ b≤r := by
  constructor
  · intro f
    exact (f b h (Nat.le_refl _)).2
  · intro e d _ z
    exact ⟨rfl,Nat.le_trans z e⟩

end Talmud.OliveReach
