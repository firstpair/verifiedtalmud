import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 39a:9-10. Rabbi’s three windings per set are followed by a range from seven through thirteen sets.
MODEL: Use exactly three turns in each minimally wound set. Additional turns within a set are excluded, so thirty-nine bounds only the minimal-turn construction.
-/
namespace Talmud.WindingsSetBounds
open Catalog

def test (v : Person) (s t : Nat) := v=«rabi» ∧ (7≤s ∧ s≤13 ∧ t=3*s)

theorem criterion (s t : Nat) (q : test «rabi» s t) :
    21≤t ∧ t≤39 ∧ t-21=3*(s-7) := by
  simp [test] at * <;> grind

theorem boundary (s t n : Nat) (q : test «rabi» s t) :
    test «rabi» (s+n) (t+3*n) ↔ n≤13-s := by
  simp [test] at * <;> grind

end Talmud.WindingsSetBounds
