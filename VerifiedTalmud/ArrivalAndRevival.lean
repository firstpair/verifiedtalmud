import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:11. Resh Lakish’s priority account raises the question about Babylonian teachers which Rabbi Simai answers by arrival in the Land.
MODEL: Use an ordered narrative time. Let a be arrival, b revival on arrival and f earliest revival there. Assume priority means f≤b without requiring a strict gap. The homily supplies no dates.
-/
namespace Talmud.ArrivalAndRevival
open Catalog

def test (v w : Person) (a b f : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rebbi-simai» ∧ (b=a ∧ f≤b)

theorem criterion (a b f : Nat) (q : test «rabbi-shimon-b-lakish» «rebbi-simai» a b f) :
    (b=f ↔ a≤f) ∧ (f<b ↔ f<a) := by
  simp [test,«rabbi-shimon-b-lakish»,«rebbi-simai»] at * <;> grind

theorem boundary (a b f x : Nat) (q : test «rabbi-shimon-b-lakish» «rebbi-simai» a b f) :
    test «rabbi-shimon-b-lakish» «rebbi-simai» (a+x) (b+x) f ∧ (b+x-f=b-f+x) := by
  simp [test,«rabbi-shimon-b-lakish»,«rebbi-simai»] at * <;> grind

end Talmud.ArrivalAndRevival
