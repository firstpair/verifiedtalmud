import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:8:5. Rav and Shmuel require two courts. Rabbi Yohanan allows a court and house or house and shop.
MODEL: Compare the expressly listed configurations with two entries and at most one shop. Treat two courts as accepted throughout.
-/
namespace Talmud.AlleyCourtCounts
open Catalog

def test (v : Person) (c h s : Nat) := c+h+s=2 ∧ ((v=«rav» ∨ v=«shmuel-(amora)») ∧ 2≤c ∨ v=«rabbi-yochanan-b-napacha» ∧ (c=2 ∨ h=1))

theorem criterion (c h s : Nat) :
    test «rabbi-yochanan-b-napacha» c h s ∧ ¬test «rav» c h s ↔ h=1 ∧ c+s=1 := by
  simp [test,«rav»,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c h s : Nat) (q : test «rav» c h s ∨ test «shmuel-(amora)» c h s) :
    test «rabbi-yochanan-b-napacha» c h s ∧ s=0 ∧ h=0 := by
  simp [test,«rav»,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AlleyCourtCounts
