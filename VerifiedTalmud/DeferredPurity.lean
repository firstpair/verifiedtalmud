import VerifiedTalmud.Catalog

namespace Talmud.DeferredPurity
open Catalog
set_option autoImplicit false

def obstacles (p : Person) (sabbath impure : Prop) (overrideDay overrideImpurity : Prop) :=
  (sabbath → overrideDay) ∧ (impure → overrideImpurity) ∧
  (overrideImpurity → p = «rabbi-yehudah-b-ilai»)

theorem possible (s i : Prop) (p : Person) :
    (∃ d u : Prop, obstacles p s i d u) ↔ (i → p = «rabbi-yehudah-b-ilai») := by
  constructor
  · rintro ⟨_, _, _, a,b⟩
    exact fun h => b (a h)
  · intro h
    exact ⟨True,i,fun _ => trivial,id,h⟩

theorem insufficient (s i : Prop) :
    ((∃ d : Prop, obstacles «rabbi-yehudah-b-ilai» s i d True) ∧
      ¬(∃ d : Prop, obstacles «rabbi-yehudah-b-ilai» s i d False)) ↔ i := by
  simp [obstacles]
  constructor
  · rintro ⟨_,h⟩
    exact h True (fun _ => trivial)
  · intro h
    exact ⟨⟨True,fun _ => trivial⟩, fun _ _ => h⟩

end Talmud.DeferredPurity
