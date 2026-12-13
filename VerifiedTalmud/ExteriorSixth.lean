import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 90a:5. Shmuel's standard-measure ceiling, read by the external sixth in 90b:1.
MODEL: A rise is at most one sixth of the final, enlarged amount. The local English phrase ‘of its previous value’ about coinage is not used.
-/
namespace Talmud.ExteriorSixth
open Catalog

def allowed (v : Person) (base rise : Nat) :=
  v=«shmuel-(amora)» ∧ 6*rise≤base+rise

theorem equivalent (n k : Nat) :
    allowed «shmuel-(amora)» n k ↔ 5*k≤n := by
  simp [allowed]; omega

theorem largest (n k : Nat) :
    (allowed «shmuel-(amora)» n k ∧ ¬allowed «shmuel-(amora)» n (k+1)) ↔ k=n/5 := by
  simp only [equivalent]; omega

theorem denominator :
    allowed «shmuel-(amora)» 50 10 ∧ ¬6*10≤(50:Nat) := by
  simp [allowed]

end Talmud.ExteriorSixth
