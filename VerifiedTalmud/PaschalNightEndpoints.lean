import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 9a:14-16. Rabbi Elazar ben Azarya derives midnight. Rabbi Akiva extends until the time of haste while retaining the night restriction.
MODEL: Use exclusive endpoints in elapsed night units. Assume haste at night’s end, later than midnight.
-/
namespace Talmud.PaschalNightEndpoints
open Catalog

def test (v : Person) (midnight dawn instant : Nat) := midnight<dawn ∧ (v=«rabbi-elazar-b-azaryah» ∧ instant<midnight ∨ v=«rabbi-akiva» ∧ instant<dawn)

theorem criterion (m d t : Nat) :
    test «rabbi-akiva» m d t ∧ ¬test «rabbi-elazar-b-azaryah» m d t ↔ m≤t ∧ t<d := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-akiva»] at * <;> grind

theorem boundary (m d t k : Nat) (h : test «rabbi-elazar-b-azaryah» m d t) :
    test «rabbi-akiva» m d (t+k) ∧ ¬test «rabbi-elazar-b-azaryah» m d (t+k) ↔ m-t≤k ∧ k<d-t := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-akiva»] at * <;> grind

end Talmud.PaschalNightEndpoints
