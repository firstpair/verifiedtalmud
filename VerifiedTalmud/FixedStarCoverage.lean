import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 94a:10. Rabbi Natan reasons from walking in the four directions to the inhabited region lying under a single star.
MODEL: Keep the same star throughout. Let f be the locations tested and g the locations under the star, indexed abstractly. Test exactly when evidence on f implies coverage of a proposed region r, without asserting astronomical accuracy.
-/
namespace Talmud.FixedStarCoverage
open Catalog

def test (v : Person) (f g : Nat → Prop) := v=«rabbi-natan-habavli» ∧ (∀ i, f i → g i)

theorem criterion (f r : Nat → Prop) :
    (∀ g, test «rabbi-natan-habavli» f g → test «rabbi-natan-habavli» r g) ↔ (∀ i, r i → f i) := by
  constructor
  · intro h
    exact (h f ⟨rfl,fun _ p => p⟩).2
  · intro h g k
    exact ⟨rfl, fun i u => k.2 i (h i u)⟩

theorem boundary (f r : Nat → Prop) (i : Nat) (p : r i) (q : ¬f i) :
    ∃ g, test «rabbi-natan-habavli» f g ∧ ¬test «rabbi-natan-habavli» r g := by
  exact ⟨f, ⟨rfl,fun _ h => h⟩, fun h => q (h.2 i p)⟩

end Talmud.FixedStarCoverage
