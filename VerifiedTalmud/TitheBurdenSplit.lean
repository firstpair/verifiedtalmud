import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 2:5:3. Rabbi Yohanan reports a court condition assigning different dues to seller and buyer.
MODEL: Compare the split with assigning both dues to the party taking the margin. Count burdens in common units without fixing rates.
-/
namespace Talmud.TitheBurdenSplit
open Catalog

def test (v w : Person) (h t s b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-yehotsadak» ∧ s=h ∧ b=t

theorem criterion (h t s b : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» h t s b) :
    s+b=h+t ∧ (s=h+t ↔ t=0) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-yehotsadak»] at * <;> grind

theorem boundary (h t s b : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» h t s b) :
    s<h+t ∧ b<h+t ↔ 0<h ∧ 0<t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-yehotsadak»] at * <;> grind

end Talmud.TitheBurdenSplit
