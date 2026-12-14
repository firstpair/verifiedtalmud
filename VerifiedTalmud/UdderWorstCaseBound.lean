import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 97b:12-14. Rav Ashi reports a dilemma over the entire udder or the unmeasurable quantity released.
MODEL: Use sixty times the chosen volume as the numerical comparison in the translation. Allow any release through the full volume as a conservative interval. Separate the second pot rationale.
-/
namespace Talmud.UdderWorstCaseBound
open Catalog

def test (v : Person) (u p : Nat) := v=«rav-ashi» ∧ (60*u≤p)

theorem criterion (u p : Nat) :
    test «rav-ashi» u p ↔ ∀ r : Nat, r≤u → 60*r≤p := by
  constructor
  · simp [test] <;> grind
  · intro h
    exact ⟨rfl,h u (Nat.le_refl _)⟩

theorem boundary (u p r : Nat) (q : 60*r≤p) :
    ¬test «rav-ashi» u p ↔ p-60*r<60*(u-r) := by
  simp [test] at * <;> grind

end Talmud.UdderWorstCaseBound
