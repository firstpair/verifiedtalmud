import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 11b:3. Rabbi Eliezer distinguishes a year-round sin offering from a Paschal offering fit only at its appointed time.
MODEL: Model a closed interval on one year’s ordered time scale. Compare only the self-fitness premise used to resist the analogy.
-/
namespace Talmud.PaschalAnalogyInterval
open Catalog

def test (v : Person) (s : Prop) (a b t : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((s ∨ a≤t ∧ t≤b))

theorem criterion (a b t : Nat) :
    test «rabbi-eliezer-b-hyrcanus» True a b t ∧ ¬test «rabbi-eliezer-b-hyrcanus» False a b t ↔ t<a ∨ b<t := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbi-eliezer-b-hyrcanus» False a b x) (q : test «rabbi-eliezer-b-hyrcanus» False a b y) :
    y-x≤b-a ∧ (y-x=b-a → x=a ∧ y=b) := by
  simp [test] at * <;> grind

end Talmud.PaschalAnalogyInterval
