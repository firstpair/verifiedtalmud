import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 71a:5-6. Reish Lakish reports bar Tutni’s asymmetric reading of Rabbi Yehoshua’s separation by dishes.
MODEL: One lapse, one type, two dishes. Restrict to half or full olive portions in half-olive units.
-/
namespace Talmud.DishAsymmetry
open Catalog

def test (v : Person) (a b : Nat) := if v=«rabbi-yehoshua-b-hananyah» ∧ a≥2 ∧ b≥2 then 2 else (if a+b≥2 then 1 else 0 : Nat)

theorem pooled (a b : Nat) (h : 1≤a) (k : a≤2) (i : 1≤b) (j : b≤2) :
    test «rabbi-yehoshua-b-hananyah» a b=1 ↔ a+b<4 := by
  simp [test]; split <;> (try split) <;> omega

theorem benefit (a b : Nat) (h : a≤2) (k : b≤2) :
    a/2+b/2<test «rabbi-yehoshua-b-hananyah» a b ↔ a=1 ∧ b=1 := by
  simp [test]; split <;> (try split) <;> omega

end Talmud.DishAsymmetry
