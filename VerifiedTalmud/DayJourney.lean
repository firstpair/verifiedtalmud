import VerifiedTalmud.Catalog
/-! Pesachim 93b:11–14, 94a:4–8. SOURCE: the forty mil attributed
to Rabbi Yohanan are separable from the apportionment. MODEL: use
equal morning and afternoon walks and equal margins, in whole mil.
A boundary is reached too late if reached exactly at the cutoff. -/
namespace Talmud.DayJourney
open Catalog

def daily (via sage : Person) (n : Nat) :=
  via = «rabbah-bar-bar-chanah» ∧ sage = «rabbi-yochanan-b-napacha» ∧ n = 10*4
def split (p : Person) (edge half : Nat) :=
  daily «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» (2*edge+2*half) ∧
  (((p = ulla ∨ p = rava) ∧ edge = 5) ∨ (p = «rabbi-yehudah-b-ilai» ∧ edge = 4))

theorem family (e h : Nat) :
    daily «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» (2*e+2*h) ↔ e+h = 20 := by
  simp [daily]; omega

theorem dependence {a b x y : Nat}
    (u : daily «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» (2*a+2*x))
    (v : daily «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» (2*b+2*y)) :
    (a < b ↔ y < x) ∧ a+x = b+y := by
  rw [family] at u v
  omega

theorem readings (e h : Nat) :
    (split ulla e h ↔ e = 5 ∧ h = 15) ∧
    (split rava e h ↔ split ulla e h) ∧
    (split «rabbi-yehudah-b-ilai» e h ↔ e = 4 ∧ h = 16) := by
  simp [split,family,ulla,rava,«rabbi-yehudah-b-ilai»]; omega

theorem compatible :
    split ulla 5 15 ∧ split «rabbi-yehudah-b-ilai» 4 16 ∧
    ¬ ∃ e h, split rava e h ∧ split «rabbi-yehudah-b-ilai» e h := by
  refine ⟨(readings 5 15).1.mpr ⟨rfl,rfl⟩, (readings 4 16).2.2.mpr ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨e,h,u,v⟩
  rw [(readings _ _).2.1,(readings _ _).1] at u
  rw [(readings _ _).2.2] at v
  omega

def tooFar (p : Person) (m : Nat) := ∃ e h, split p e h ∧ h ≤ m

theorem frontier (m : Nat) :
    (tooFar ulla m ↔ 15 ≤ m) ∧
    (tooFar «rabbi-yehudah-b-ilai» m ↔ 16 ≤ m) := by
  simp only [tooFar, (readings _ _).1, (readings _ _).2.2]
  simp [and_assoc]

theorem affected (m : Nat) :
    ¬ (tooFar ulla m ↔ tooFar «rabbi-yehudah-b-ilai» m) ↔ m = 15 := by
  rw [(frontier m).1,(frontier m).2]; omega

def observed (traveler : Person) (m : Nat) := traveler = lot ∧ m = 5

theorem haste (e h extra : Nat) (a : split «rabbi-yehudah-b-ilai» e h) :
    observed lot (e+extra) ↔ extra = 1 := by
  rw [(readings _ _).2.2] at a
  simp [observed]; omega

def distant (p : Person) (first later : Prop) :=
  (p = ulla ∧ ¬ first) ∨ (p = «rav-yehudah-b-yechezkel» ∧ ¬ later)

theorem later_test (early late : Prop) (h : early → late) :
    (distant «rav-yehudah-b-yechezkel» early late → distant ulla early late) ∧
    ((distant ulla early late ∧ ¬ distant «rav-yehudah-b-yechezkel» early late) ↔
      ¬ early ∧ late) := by
  simp [distant,ulla,«rav-yehudah-b-yechezkel»]; grind

end Talmud.DayJourney
