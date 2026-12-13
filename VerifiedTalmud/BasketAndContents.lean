import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 10:2:1-2. The basket rule requires the whole basket and Rabbi Yoḥanan’s cloth analogy challenges the proposed dried-fig portion exception.
MODEL: Test the implication of treating contents as one unit against counting integral loose portions in common units.
-/
namespace Talmud.BasketAndContents
open Catalog

def test (v : Person) (w : Prop) (x t q : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (x≤t ∧ q≤x ∧ (w → t≤x))

theorem criterion (x t q : Nat) :
    test «rabbi-yochanan-b-napacha» False x t q ∧ ¬test «rabbi-yochanan-b-napacha» True x t q ↔ q≤x ∧ x<t := by
  simp [test] at * <;> grind

theorem boundary (x t q k : Nat) (h : test «rabbi-yochanan-b-napacha» False x t q) :
    test «rabbi-yochanan-b-napacha» True (x+k) t q ↔ k=t-x := by
  simp [test] at * <;> grind

end Talmud.BasketAndContents
