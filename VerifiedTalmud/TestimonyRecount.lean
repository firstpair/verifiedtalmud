import VerifiedTalmud.Catalog

namespace Talmud.TestimonyRecount
open Catalog

/- SOURCE: Yevamot 88b:10–14.
MODELING: Two reported readings of Nehemiah. Model the first witness and two opposing women, keeping the alternative rule for a qualified initial witness separate. The extra supporting voice is conditional on counting her contradiction. -/

def outweighs (p : Person) (revised qualified : Prop) (against support : Nat) :=
  p = «rabbi-nehemiyah» ∧ ¬ (revised ∧ qualified) ∧ support < against

theorem variant (q : Prop) :
    (outweighs «rabbi-nehemiyah» False q 2 1 ∧
      ¬ outweighs «rabbi-nehemiyah» True q 2 1) ↔ q := by
  simp [outweighs]

theorem swing (a s : Nat) (q r : Prop) :
    (outweighs «rabbi-nehemiyah» r q a s ∧ ¬ outweighs «rabbi-nehemiyah» r q a (s+1)) ↔
      ¬ (r ∧ q) ∧ a = s+1 := by
  simp [outweighs]
  <;> grind

theorem tie (r q : Prop) :
    ¬ outweighs «rabbi-nehemiyah» r q 2 2 ∧
      (outweighs «rabbi-nehemiyah» r q 2 1 ↔ ¬ (r ∧ q)) := by
  simp [outweighs]

end Talmud.TestimonyRecount
