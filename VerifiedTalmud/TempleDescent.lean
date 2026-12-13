import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 54b:7. David and Samuel in Rava's account at :3–7, using the alternative proximity rationale.
MODEL: Hypothetical slope where each step down decreases separation by one unit. No actual dimensions inferred.
-/
namespace Talmud.TempleDescent
open Catalog

def feasible (a b : Person) (drop gap cap : Nat) :=
  a=«king-david» ∧ b=«samuel-(prophet)» ∧ 0<drop ∧ gap-drop≤cap

theorem minimum (d g c : Nat) (h : c<g) :
    feasible «king-david» «samuel-(prophet)» d g c ↔ g-c≤d := by
  simp [feasible]; omega

theorem bounded (m g c : Nat) (h : c<g) :
    (∃ d, d≤m ∧ feasible «king-david» «samuel-(prophet)» d g c) ↔ g≤m+c := by
  simp [feasible]; constructor
  · rintro ⟨d,x,y,z⟩; omega
  · intro _; exact ⟨m,by omega,by omega,by omega⟩

end Talmud.TempleDescent
