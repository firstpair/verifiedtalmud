import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:8:1-2. Rabbi Hanan requires uninterrupted observation in the case of the used press.
MODEL: For the initial mixed handling case model only what the stated permission covers, with fractions in the cistern and elsewhere counted in whole units. Zero covered under lost supervision makes no independent claim about prohibition.
-/
namespace Talmud.WatchedWinePartition
open Catalog

def test (v : Person) (g : Prop) (c r t : Nat) := v=«rebbi-hanan» ∧ ((g → t=r) ∧ (¬g → t=0) ∧ t≤c+r)

theorem criterion (g : Prop) (c r t : Nat) (h : test «rebbi-hanan» g c r t) :
    t=c+r ↔ c=0 ∧ (g ∨ r=0) := by
  by_cases hg : g <;> simp [test, hg] at * <;> omega

theorem boundary (c r t : Nat) :
    test «rebbi-hanan» True c r t ∧ test «rebbi-hanan» False c r t ↔ t=0 ∧ r=0 := by
  simp [test] at * <;> grind

end Talmud.WatchedWinePartition
