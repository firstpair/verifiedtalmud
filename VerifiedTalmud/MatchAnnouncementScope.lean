import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22a:20-21. The reply separates Rav’s prenatal announcement from Yoḥanan’s difficult matchmaking by first and second unions.
MODEL: Record scope of each explanation on these two unions only. Place announcement and formation on a whole-day timeline.
-/
namespace Talmud.MatchAnnouncementScope
open Catalog

def test (v : Person) (second : Prop) (voice formed : Nat) := v=«rav» ∧ ¬second ∧ voice+40=formed ∨ v=«rabbi-yochanan-b-napacha» ∧ second

theorem criterion (s : Prop) (v f : Nat) :
    (test «rav» s v f ∨ test «rabbi-yochanan-b-napacha» s v f) ∧ (test «rav» (¬s) v f ∨ test «rabbi-yochanan-b-napacha» (¬s) v f) ↔ v+40=f := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s : Prop) (v f : Nat) (_h : test «rav» s v f ∨ test «rabbi-yochanan-b-napacha» s v f) (_k : f<40) :
    s ∧ ¬test «rav» s v f := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MatchAnnouncementScope
