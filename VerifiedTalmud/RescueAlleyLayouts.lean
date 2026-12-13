import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 117a:4-5. Rav Ḥisda and Rabba identify different three-wall and two-wall examples of a closed alley with two posts.
MODEL: Classify only each explicit example, not all alleys or the final halakha.
-/
namespace Talmud.RescueAlleyLayouts
open Catalog

def test (v : Person) (walls posts : Nat) := posts=2 ∧ walls=(if v=«rav-chisda» then 3 else 2)

theorem translate (w p : Nat) :
    test «rav-chisda» (w+1) p ↔ test «rabbah-b-nachmani» w p := by
  simp [test,«rav-chisda»,«rabbah-b-nachmani»] at * <;> omega

theorem diagnosis (w p : Nat) :
    (test «rav-chisda» w p ∨ test «rabbah-b-nachmani» w p) ↔ p=2 ∧ 4≤w+p ∧ w+p≤5 := by
  simp [test,«rav-chisda»,«rabbah-b-nachmani»] at * <;> omega

end Talmud.RescueAlleyLayouts
