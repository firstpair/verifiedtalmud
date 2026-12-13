import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 33b:5-8. Rav Pappa’s proposal puts the blood before both lamp groups. Rabbi Yoḥanan requires an intervening service while Reish Lakish’s rationale can allow a break.
MODEL: Assume a perceptible pause between ordered lamp groups and blood as the only possible intervening service.
-/
namespace Talmud.LampSeparation
open Catalog

def test (v : Person) (five blood two : Nat) := five<two ∧ (v=«rabbi-shimon-b-lakish» ∨ five<blood ∧ blood<two)

theorem precedence (a b c : Nat) (h : b<a) (k : a<c) :
    test «rabbi-shimon-b-lakish» a b c ∧ ¬test «rabbi-yochanan-b-napacha» a b c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem room (a c : Nat) :
    (∃ b, test «rabbi-yochanan-b-napacha» a b c) ↔ a+2≤c := by
  constructor
  · rintro ⟨b,h⟩; simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at h; omega
  · intro h; exact ⟨a+1,by simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]; omega⟩

end Talmud.LampSeparation
