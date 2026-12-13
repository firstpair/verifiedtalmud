import VerifiedTalmud.Catalog

namespace Talmud.EarthMeasures
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:5:1.
MODELING: Use symbolic amounts for the two seals or for the two fertilizing tasks, with no assumption which takes more. A threshold is reached at equality. -/

def reaches (p : Option Person) (aq sages n : Nat) :=
  n≥(if p=some Person.akiva then aq else sages)

theorem order (a b : Nat) : (∀ n, reaches (some Person.akiva) a b n → reaches none a b n) ↔ b≤a := by
  simp [reaches]
  constructor
  · intro h; exact h a (by omega)
  · intro h n hx; omega

theorem window (a b n : Nat) (h : a≤b) : (¬(reaches (some Person.akiva) a b n ↔ reaches none a b n)) ↔ a≤n ∧ n<b := by
  simp [reaches] <;> omega

end Talmud.EarthMeasures
