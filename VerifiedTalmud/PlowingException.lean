import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 107a:2-3. Abaye explains the rotation rationale. The Gemara qualifies it for repeated plowing.
MODEL: Compare two consecutive seasons with two crops and two directions. Model satisfaction of the stated rationale only, without predicting agricultural outcomes.
-/
namespace Talmud.PlowingException
open Catalog

def clear (v : Person) (plowed : Prop) (grain axis : Bool) :=
  v=«abaye» ∧ (plowed ∨ (grain=true ∧ axis=true))

theorem exceptional (g a : Bool) :
    clear «abaye» True g a ∧ ¬clear «abaye» False g a ↔ g=false ∨ a=false := by
  cases g <;> cases a <;> simp [clear]

theorem forced (g a b c : Bool) (h : clear «abaye» False (g != b) (a != c)) :
    b=(!g) ∧ c=(!a) := by
  cases g <;> cases a <;> cases b <;> cases c <;> simp [clear] at *

end Talmud.PlowingException
