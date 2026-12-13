import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 2:4:5. Aquila interprets the final word as a world without death.
MODEL: Compare a bound-free reading with any proposed last moment. Natural times index continued life beyond entry and presuppose no duration for a generation.
-/
namespace Talmud.AquilasEndlessness
open Catalog

def test (v : Person) (entry : Nat) (alive : Nat → Prop) := v=«aquilas» ∧ ∀ t, entry≤t → alive t

theorem criterion (e : Nat) (a : Nat → Prop) (h : test «aquilas» e a) (bound : Nat) :
    ∃ t, bound<t ∧ a t := by
  exact ⟨e+bound+1,by omega,h.2 _ (by omega)⟩

theorem boundary (e f : Nat) (a : Nat → Prop) :
    test «aquilas» (min e f) a ↔ test «aquilas» e a ∧ test «aquilas» f a := by
  simp [test] at * <;> grind

end Talmud.AquilasEndlessness
