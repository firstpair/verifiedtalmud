import VerifiedTalmud.Catalog
/-! Shabbat 34b:3,5–6 and 35a:1,5. SOURCE: two readings of Rabbi
Yehuda transmitted via Rav Yehuda in Shmuel's name. MODEL: common end
at full fading, positive duration of walking a mil in exact ticks.
No conversion to clock minutes or astronomical assumptions. -/
namespace Talmud.TwilightSpan
open Catalog

structure Sky where
  red : Nat
  fading : Nat
def measure (reporter : Person) (mil : Nat) (x : Sky) :=
  (reporter = «rabbah-b-nachmani» ∧ 4*(x.red+x.fading) = 3*mil) ∨
  (reporter = «rav-yosef-b-chiyya» ∧ 3*x.fading = 2*mil)
def fits (mil : Nat) (x : Sky) :=
  measure «rabbah-b-nachmani» mil x ∧ measure «rav-yosef-b-chiyya» mil x

theorem solve (mil : Nat) (x : Sky) :
    (measure «rabbah-b-nachmani» mil x ∧ measure «rav-yosef-b-chiyya» mil x) ↔
    mil = 12*x.red ∧ x.fading = 8*x.red := by
  simp [measure,show «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» by decide,
    show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide]; omega

theorem exact_ticks (mil : Nat) :
    (∃ x, measure «rabbah-b-nachmani» mil x ∧ measure «rav-yosef-b-chiyya» mil x) ↔
    mil % 12 = 0 := by
  simp only [solve]
  constructor
  · rintro ⟨x,h⟩; omega
  · intro h
    exact ⟨⟨mil/12,8*(mil/12)⟩,by simp; omega,rfl⟩

theorem unique (mil : Nat) (x y : Sky) (h : fits mil x) (k : fits mil y) : x = y := by
  cases x; cases y
  simp [fits,solve] at *
  grind

def during (p : Person) (x : Sky) (t : Nat) :=
  t < x.red+x.fading ∧ (p = «rabbah-b-nachmani» ∨ (p = «rav-yosef-b-chiyya» ∧ x.red ≤ t))

theorem gap (mil : Nat) (x : Sky) (h : fits mil x) (t : Nat) :
    (during «rabbah-b-nachmani» x t ∧ ¬ during «rav-yosef-b-chiyya» x t) ↔ 12*t < mil := by
  have := (solve mil x).mp h
  simp [during,show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide]; omega

theorem common (mil : Nat) (x : Sky) (h : fits mil x) (t : Nat) :
    (during «rabbah-b-nachmani» x t ∧ during «rav-yosef-b-chiyya» x t) ↔
    mil ≤ 12*t ∧ 4*t < 3*mil := by
  have := (solve mil x).mp h
  simp [during,show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide]; omega

def shorter (p : Person) (mil t : Nat) := p = «rabbi-nehemiyah» ∧ 2*t < mil

theorem three_way (mil : Nat) (x : Sky) (h : fits mil x) (t : Nat) :
    (shorter «rabbi-nehemiyah» mil t ∧ during «rabbah-b-nachmani» x t ∧
      during «rav-yosef-b-chiyya» x t) ↔ mil ≤ 12*t ∧ 2*t < mil := by
  rw [common mil x h t]
  simp [shorter]; omega

theorem later (mil : Nat) (x : Sky) (h : fits mil x) (t : Nat) :
    (during «rav-yosef-b-chiyya» x t ∧ ¬ shorter «rabbi-nehemiyah» mil t) ↔
    2*t ≥ mil ∧ 4*t < 3*mil := by
  have := (solve mil x).mp h
  simp [during,shorter,show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide]; omega

theorem incomparable (mil : Nat) (x : Sky) (h : fits mil x) (pos : 0 < mil) :
    (∃ t, shorter «rabbi-nehemiyah» mil t ∧ ¬ during «rav-yosef-b-chiyya» x t) ∧
    (∃ t, during «rav-yosef-b-chiyya» x t ∧ ¬ shorter «rabbi-nehemiyah» mil t) := by
  have := (solve mil x).mp h
  refine ⟨⟨0,?_⟩,⟨mil/2,(later mil x h _).mpr (by omega)⟩⟩
  simp [shorter,during,show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide]; omega
end Talmud.TwilightSpan
