import VerifiedTalmud.Catalog

namespace Talmud.ShoulderChain
open Catalog

/- SOURCE: Niddah 24b:21.
MODELING: Model successive reported shoulder comparisons as strict inequalities in common discrete units. No conversion to real stature or comparison of generations’ maxima. -/

def sequence (p : Person) (hiyya : Nat) (teacher : Nat) (student : Nat) (attendant : Nat) := p=rav ∧ attendant<student ∧ student<teacher ∧ teacher<hiyya

theorem minimumSpread (hiyya : Nat) (teacher : Nat) (student : Nat) (attendant : Nat) : sequence rav hiyya teacher student attendant → attendant+3≤hiyya := by
  unfold sequence at *
  grind

theorem middlePosition (hiyya : Nat) (teacher : Nat) (student : Nat) (attendant : Nat) : sequence rav hiyya teacher student attendant → attendant+3=hiyya → teacher=attendant+2 := by
  unfold sequence at *
  grind

end Talmud.ShoulderChain
