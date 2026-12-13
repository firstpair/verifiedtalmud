import VerifiedTalmud.Catalog

namespace Talmud.AlleyCombinations
open Catalog

/- SOURCE: Eruvin 11b:19.
MODELING: Count installed posts on distinct sides. The school positions are collective and Eliezer’s test requires both posts. -/

def both (posts : Nat) (beam : Prop) := posts≥1 ∧ beam

def eitherSide (posts : Nat) (beam : Prop) := posts≥1 ∨ beam

def double (p : Person) (posts : Nat) := p=Person.eliezer ∧ posts=2

theorem strictAlternatives (posts : Nat) (beam : Prop) : posts≤2 → (eitherSide posts beam ∧ ¬both posts beam ∧ ¬double Person.eliezer posts ↔ (beam ∧ posts=0) ∨ (¬beam ∧ posts=1)) := by
  unfold both eitherSide double at *
  grind

theorem incomparableRequirements (posts : Nat) (beam : Prop) : double Person.eliezer posts ∧ ¬both posts beam ↔ posts=2 ∧ ¬beam := by
  unfold both double at *
  grind

end Talmud.AlleyCombinations
