import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 21a:7-8. Rabbi Elazar ben Azarya’s midnight cutoff is contrasted with the entire night reading.
MODEL: Count elapsed units from nightfall and let m be the midpoint of a night of length twice m. Use exclusive upper endpoints.
-/
namespace Talmud.PaschalMidnightWindow
open Catalog

def test (v : Person) (b : Prop) (m t : Nat) := v=«rabbi-elazar-b-azaryah» ∧ ((b ∧ t<m ∨ ¬b ∧ t<2*m))

theorem criterion (m t : Nat) :
    test «rabbi-elazar-b-azaryah» False m t ∧ ¬test «rabbi-elazar-b-azaryah» True m t ↔ m≤t ∧ t<2*m := by
  simp [test] at * <;> omega

theorem boundary (m t : Nat) (q : test «rabbi-elazar-b-azaryah» True m t) :
    test «rabbi-elazar-b-azaryah» False m (t+m) ∧ ¬test «rabbi-elazar-b-azaryah» True m (t+m) := by
  simp [test] at * <;> omega

end Talmud.PaschalMidnightWindow
