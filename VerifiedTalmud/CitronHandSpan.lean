import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 31b:7-8. Rabbi Yehuda requires an egg at minimum and room for two in one hand at maximum. Rabbi Yose allows one in two hands.
MODEL: Stylize holding capacity by additive units with equal hands. Apply the egg floor to Yehuda only. This does not decide the beauty argument.
-/
namespace Talmud.CitronHandSpan
open Catalog

def fits (v : Person) (egg hand fruit : Nat) :=
  if v=«rabbi-yehudah-b-ilai» then egg≤fruit ∧ 2*fruit≤hand else fruit≤hand+hand

theorem existsSize (e h : Nat) :
    (∃ f, fits «rabbi-yehudah-b-ilai» e h f) ↔ 2*e≤h := by
  constructor
  · rintro ⟨f,k⟩; simp [fits] at k; omega
  · intro k; exact ⟨e,by simp [fits,k]⟩

theorem upperGap (e h f : Nat) (k : e≤f) :
    (fits «rabbi-yose-b-chalafta» e h f ∧ ¬fits «rabbi-yehudah-b-ilai» e h f) ↔ h/2<f ∧ f≤2*h := by
  simp [fits,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»]; omega

end Talmud.CitronHandSpan
