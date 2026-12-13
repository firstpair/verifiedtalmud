import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 30a:1-2. Rabbi Elazar son of Rabbi Shimon excludes a second officiant. The challenge substitutes a change of scarves.
MODEL: One valid service requires one officiant. Each phase has a separate set of garments, with only the final set affected on the completion hypothesis.
-/
namespace Talmud.GarmentChangeCase
open Catalog

def test (v : Person) (workers early late total : Nat) := v=«rabbi-elazar-b-shimon» ∧ workers=1 ∧ early+late=total

theorem criterion (w e l t : Nat) (h : test «rabbi-elazar-b-shimon» w e l t) :
    0<l ∧ l<t ↔ 0<e ∧ 0<l := by
  simp [test] at * <;> grind

theorem boundary (w e l t : Nat) (h : test «rabbi-elazar-b-shimon» w e l t) :
    test «rabbi-elazar-b-shimon» w (e+1) l (t+1) ∧ ¬test «rabbi-elazar-b-shimon» (w+1) e l t := by
  simp [test] at * <;> grind

end Talmud.GarmentChangeCase
