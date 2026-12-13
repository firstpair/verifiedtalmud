import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:2:4. Zeira challenges a sequential reading. Hananiah son of Hillel proposes simultaneous discharge. See 1:2:1 for the House of Shammai's original ruling.
MODEL: Test whether the second application is blocked because the portion is already ordinary. Ignore all other requirements.
-/
namespace Talmud.HeaveTiming
open Catalog

def avoids (v : Person) (held lower : Nat) :=
  v = «rebbi-hananiah-b-rebbi-hillel» ∧ ¬ held < lower

theorem onlySimultaneous (x y : Nat) (order : x ≤ y) :
    avoids «rebbi-hananiah-b-rebbi-hillel» x y ↔ x = y := by
  simp [avoids]
  omega

theorem noDelay (x d : Nat) :
    avoids «rebbi-hananiah-b-rebbi-hillel» x (x+d) ↔ d = 0 := by
  simp [avoids]

theorem orderMatters :
    ∃ x y, avoids «rebbi-hananiah-b-rebbi-hillel» x y ∧ x ≠ y := by
  exact ⟨1,0,by simp [avoids]⟩

end Talmud.HeaveTiming
