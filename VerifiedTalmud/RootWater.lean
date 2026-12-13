import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:3:5. Yose ben Kippar transmits the distinction in the name of Eleazar ben Shammua. Both reports allow indirect flow to the roots, but direct application divides the houses.
MODEL: Track units reaching the roots by direct application or runoff. No assumption that all water reaches them.
-/
namespace Talmud.RootWater
open Catalog

def permitted (report : Person) (hillel : Bool) (direct : Nat) :=
  report = «rabbi-elazar-b-shamua» ∧ (hillel = true ∨ direct = 0)

theorem disputed (d : Nat) :
    permitted «rabbi-elazar-b-shamua» true d ∧ ¬ permitted «rabbi-elazar-b-shamua» false d
    ↔ 0 < d := by
  simp [permitted]
  omega

theorem sameResult (n : Nat) (h : 0 < n) :
    ∃ d r d' r' : Nat, d+r = n ∧ d'+r' = n ∧
      permitted «rabbi-elazar-b-shamua» false d ∧ ¬ permitted «rabbi-elazar-b-shamua» false d' := by
  exact ⟨0,n,n,0,by simp [permitted,Nat.ne_of_gt h]⟩

theorem distribution (n d r : Nat) (h : d+r=n) :
    permitted «rabbi-elazar-b-shamua» false d ↔ r=n := by
  simp [permitted]
  omega

end Talmud.RootWater
