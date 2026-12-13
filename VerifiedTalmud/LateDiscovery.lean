import VerifiedTalmud.Catalog

namespace Talmud.LateDiscovery
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:11:1.
MODELING: Take the thirty-day limit inclusively. Model Rabban Simeon ben Gamliel’s question as an exception for evidence first discovered later, without excusing deliberate delay of previously known evidence. Discovery is no later than production. -/

def reopen (speaker : Option Person) (found produced : Nat) :=
  produced≤30 ∨ (speaker=some «rabban-shimon-b-gamliel-(ii)» ∧ found>30)

theorem boundary (f p : Nat) (h : f≤p) :
    (reopen (some «rabban-shimon-b-gamliel-(ii)») f p ∧ ¬reopen none f p) ↔ 30<f := by
  simp [reopen]
  omega

theorem unavoidable (f : Nat) :
    (∀ p, f≤p → reopen (some «rabban-shimon-b-gamliel-(ii)») f p) ↔ 30<f := by
  constructor
  · intro h
    have z := h (f+31) (by omega)
    simp [reopen] at z
    omega
  · intro a p _
    exact Or.inr ⟨rfl,a⟩

end Talmud.LateDiscovery
