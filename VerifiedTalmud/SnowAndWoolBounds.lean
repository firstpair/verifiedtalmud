import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 9:3:7. Rabbi Eliezer and Rabbi Yehoshua compare the snow image to different spans of years and use wool beyond them.
MODEL: Use symbolic bounds for the heaven-earth and patriarchal spans without assigning values or ordering.
-/
namespace Talmud.SnowAndWoolBounds
open Catalog

def test (v : Person) (h p s : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ s≤h ∨ v=«rabbi-yehoshua-b-hananyah» ∧ s≤p

theorem criterion (h p s : Nat) :
    test «rabbi-eliezer-b-hyrcanus» h p s ∧ ¬test «rabbi-yehoshua-b-hananyah» h p s ↔ p<s ∧ s≤h := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (h p : Nat) :
    (∀ s, test «rabbi-eliezer-b-hyrcanus» h p s → test «rabbi-yehoshua-b-hananyah» h p s) ↔ h≤p := by
  constructor
  · intro k
    have r := k h
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at r <;> omega
  · intro k s
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] <;> omega

end Talmud.SnowAndWoolBounds
