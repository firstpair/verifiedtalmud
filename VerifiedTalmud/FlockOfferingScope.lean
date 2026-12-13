import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 2:4:3. Rabbi Yohanan’s flock argument is narrowed through the objections and Rabbi Bun bar Kahana’s ram exception.
MODEL: Among offerings admitting small cattle exclude those also admitting large cattle and those restricted to rams. Model the proposed test before later qualifications.
-/
namespace Talmud.FlockOfferingScope
open Catalog

def test (v w : Person) (c l r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rebbi-abbin-b-cahana» ∧ ( c ∧ ¬l ∧ ¬r)

theorem criterion (c l r : Prop) (h : c) :
    ¬test «rabbi-yochanan-b-napacha» «rebbi-abbin-b-cahana» c l r ↔ l ∨ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-abbin-b-cahana»] at * <;> grind

theorem boundary (l r : Prop) :
    test «rabbi-yochanan-b-napacha» «rebbi-abbin-b-cahana» True False r ∧ ¬test «rabbi-yochanan-b-napacha» «rebbi-abbin-b-cahana» True l False ↔ l ∧ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-abbin-b-cahana»] at * <;> grind

end Talmud.FlockOfferingScope
