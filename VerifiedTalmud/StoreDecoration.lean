import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 12b:7. Reish Lakish contrasts aromatic decoration with fruit on the ground of benefit from scent.
MODEL: Use that particular reason alone, counting shops with roses, myrtle, or neither in mutually exclusive groups.
-/
namespace Talmud.StoreDecoration
open Catalog

def test (v : Person) (rose myrtle fruit eligible : Nat) := v=«rabbi-shimon-b-lakish» ∧ eligible+rose+myrtle=rose+myrtle+fruit

theorem coverage (r m f e : Nat) (h : test «rabbi-shimon-b-lakish» r m f e) :
    e≤r+m+f ∧ r+m+f-e=r+m := by
  simp [test] at * <;> omega

theorem change (r m f e k : Nat) (h : test «rabbi-shimon-b-lakish» r m f e) :
    test «rabbi-shimon-b-lakish» (r+k) m (f-k) e ↔ k=0 ∨ f=0 := by
  simp [test] at * <;> omega

end Talmud.StoreDecoration
