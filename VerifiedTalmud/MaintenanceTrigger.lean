import VerifiedTalmud.Catalog

namespace Talmud.MaintenanceTrigger
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:4:1.
MODELING: Focus on the later dispute where maintenance has come due before entry. Index time in any fixed units after translating the relevant waiting period separately. Assume entry starts ordinary authority and Eliezer also accepts the earlier maintenance trigger. Exclude prior vows from this timing model. -/

def canAnnul (p : Option Person) (due entry now : Nat) :=
  entry≤now ∨ (p=some Person.eliezer ∧ due≤now)

theorem interval (d e n : Nat) :
    (canAnnul (some Person.eliezer) d e n ∧ ¬canAnnul none d e n) ↔ d≤n ∧ n<e := by
  simp [canAnnul]
  omega

theorem collision (d e : Nat) :
    (∀ n, canAnnul (some Person.eliezer) d e n ↔ canAnnul none d e n) ↔ e≤d := by
  constructor
  · intro h
    have z := h d
    simp [canAnnul] at z
    exact z
  · intro h n
    simp [canAnnul]
    omega

theorem lasts (d e k : Nat) :
    (canAnnul (some Person.eliezer) d e (d+k) ∧ ¬canAnnul none d e (d+k)) ↔ k<e-d := by
  rw [interval]
  omega

end Talmud.MaintenanceTrigger
