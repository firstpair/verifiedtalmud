import VerifiedTalmud.Catalog

namespace Talmud.TownSetbacks
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 2:7:1.
MODELING: Test Abba Shaul’s extension to non-fruit trees on trees outside the two expressly named species. Setback compliance is a separate question from compensation. Distances in whole cubits. -/

def compliant (p : Person) (barren : Prop) (d : Nat) :=
  p = «abba-shaul» ∧ 25 ≤ d ∧ (barren → 50 ≤ d)

theorem gap (b : Prop) (d : Nat) :
    (25 ≤ d ∧ ¬ compliant «abba-shaul» b d) ↔ b ∧ 25 ≤ d ∧ d < 50 := by
  simp [compliant]
  <;> grind

theorem robust (d : Nat) :
    (∀ b : Prop, compliant «abba-shaul» b d) ↔ 50 ≤ d := by
  constructor
  · intro h
    exact (h True).2.2 trivial
  · intro h b
    exact ⟨rfl,by omega,fun _ => h⟩

theorem addedDistance (d extra : Nat) :
    compliant «abba-shaul» True (d+extra) ↔ 50-d ≤ extra := by
  simp [compliant]
  <;> omega

end Talmud.TownSetbacks
