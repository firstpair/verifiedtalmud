import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 7:2:3. Resh Lakish explains the first morning grouping, followed by a second version with two additional rams.
MODEL: Follow the Hebrew הפר והאיל ואילו ואיל העם, counting both personal and communal rams in addition to the first ram. The English list omits the personal ram. Keep the total fixed and count the remainder in the afternoon.
-/
namespace Talmud.MorningRamReallocation
open Catalog

def test (v : Person) (z : Prop) (t m a : Nat) := v=«rabbi-shimon-b-lakish» ∧ (m+a=t ∧ (z → m=1+1+1+1+7) ∧ (¬z → m=1+1+7))

theorem criterion (t m a x y : Nat) (q : test «rabbi-shimon-b-lakish» False t m a) (k : test «rabbi-shimon-b-lakish» True t x y) :
    x=m+2 ∧ a=y+2 := by
  simp [test] at * <;> grind

theorem boundary (t m a : Nat) (q : test «rabbi-shimon-b-lakish» False t m a) :
    test «rabbi-shimon-b-lakish» True t (m+2) (a-2) ↔ 2≤a := by
  simp [test] at * <;> grind

end Talmud.MorningRamReallocation
