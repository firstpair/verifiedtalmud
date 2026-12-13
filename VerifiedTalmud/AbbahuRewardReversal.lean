import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:9. Rabbi Abbahu’s report of thirteen rivers contrasts their assignment with his previous fear of laboring in vain.
MODEL: On the narrative’s own measure let x and y divide the rivers between Abbahu and others, a assign all to him, and f stand for receiving nothing.
-/
namespace Talmud.AbbahuRewardReversal
open Catalog

def test (v : Person) (a f : Prop) (x y : Nat) := v=«rabbi-abahu» ∧ (x+y=13 ∧ (a → y=0) ∧ (f ↔ x=0))

theorem criterion (a f : Prop) (x y : Nat) (q : test «rabbi-abahu» a f x y) (h : a) :
    x=13 ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (x y : Nat) (q : test «rabbi-abahu» False f x y) :
    (¬f ↔ y<13) ∧ (test «rabbi-abahu» True f x y ↔ x=13) := by
  simp [test] at * <;> grind

end Talmud.AbbahuRewardReversal
