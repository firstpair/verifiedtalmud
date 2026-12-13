import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 40a:7-8. Rabbi Yehuda admits three versus five but rejects five versus seven because the sun changes side.
MODEL: Model just these two reported pairs. Test all compatibility rules that inspect only the numerical gap.
-/
namespace Talmud.SolarDiscriminator
open Catalog

def test (v : Person) (first last : Nat) := v=«rabbi-yehudah-b-ilai» ∧ first=3 ∧ last=5

theorem notGap :
    ¬∃ f : Nat → Prop, (test «rabbi-yehudah-b-ilai» 3 5 ↔ f (5-3)) ∧ (test «rabbi-yehudah-b-ilai» 5 7 ↔ f (7-5)) := by
  rintro ⟨f,a,b⟩; simp [test] at a b; contradiction

theorem solar (a b : Nat) (h : a=3 ∧ b=5 ∨ a=5 ∧ b=7) :
    (test «rabbi-yehudah-b-ilai» a b ↔ b<6) ∧ b-a=2 := by
  simp [test] at * <;> omega

end Talmud.SolarDiscriminator
