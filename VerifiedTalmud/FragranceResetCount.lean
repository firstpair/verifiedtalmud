import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 88b:5. Rabbi Yehoshua ben Levi’s homily has each utterance fill the world and the wind clear the previous fragrance.
MODEL: In a nonempty sequence count one clearing between adjacent utterances, no final clearing, and one filling per utterance. Let n count fillings, r clearings and t all events.
-/
namespace Talmud.FragranceResetCount
open Catalog

def test (v : Person) (n r t : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (n=r+1 ∧ t=n+r)

theorem criterion (n r t : Nat) (h : test «rabbi-yehoshua-b-levi» n r t) :
    t+1=2*n ∧ t=2*r+1 := by
  simp [test] at * <;> grind

theorem boundary (n r t a b c : Nat) (h : test «rabbi-yehoshua-b-levi» n r t) (k : test «rabbi-yehoshua-b-levi» a b c) :
    test «rabbi-yehoshua-b-levi» (n+a) (r+b+1) (t+c+1) ∧ ¬test «rabbi-yehoshua-b-levi» (n+a) (r+b) (t+c) := by
  simp [test] at * <;> grind

end Talmud.FragranceResetCount
