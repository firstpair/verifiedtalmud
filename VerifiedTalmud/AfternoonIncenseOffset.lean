import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:1:18. Rabbi Yirmeyah contrasts two and a half hours with three and a half. The reply removes an hour for the service.
MODEL: Count half hours in a twelve-hour day. Test adjustment of an initial remaining window.
-/
namespace Talmud.AfternoonIncenseOffset
open Catalog

def test (v : Person) (w d r : Nat) := v=«rabbi-yirmeyah» ∧ (d+r=w ∧ r=5)

theorem criterion (d : Nat) :
    test «rabbi-yirmeyah» 7 d 5 ↔ d=2 := by
  simp [test] at * <;> grind

theorem boundary (w d r k : Nat) (h : test «rabbi-yirmeyah» w d r) :
    test «rabbi-yirmeyah» (w+k) (d+k) r ∧ (test «rabbi-yirmeyah» (w+k) d r ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.AfternoonIncenseOffset
