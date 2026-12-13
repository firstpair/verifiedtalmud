import VerifiedTalmud.Catalog

namespace Talmud.ResidenceLimit
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:5:1.
MODELING: Count completed years with a fixed residence. The finite permission ends after twenty-five completed years. No decision is made about interrupted residence, heirs or the legal starting date. -/

def collects (p : Person) (father : Prop) (years : Nat) :=
  p = «rabbi-meir» ∧ (father ∨ years < 25)
def sages (father : Prop) (years : Nat) := ¬father ∨ years < 25

theorem split (f : Prop) (y : Nat) :
    (collects «rabbi-meir» f y ↔ sages f y) ↔ y < 25 := by
  unfold collects sages
  grind

theorem reverseSite (f : Prop) (y : Nat) :
    collects «rabbi-meir» f y ↔ sages (¬f) y := by
  simp [collects,sages]

theorem firstLoss (f : Prop) (y k : Nat) :
    (collects «rabbi-meir» f y ∧ ¬collects «rabbi-meir» f (y+k))
    ↔ ¬f ∧ y < 25 ∧ 25-y ≤ k := by
  simp [collects]
  <;> grind

end Talmud.ResidenceLimit
