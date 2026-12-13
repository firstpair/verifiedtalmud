import VerifiedTalmud.RainIntervals
/-! Taanit 6a:13–6b:6. SOURCE: the second rain opens one permission
and closes others. MODEL: observe just before or after a completed rain.
For vows track only whether the named endpoint is reached. Do not
assume a scheduled date is the same as an observed rainfall. -/
namespace Talmud.SecondRain
open Catalog
inductive Matter where | vowEnd | olives | path | fodder
open Matter

def reports (p : Person) (m : Matter) :=
  match m with
  | vowEnd => p = «rav-zera»
  | olives => p = «rav-zevid»
  | path => p = «rav-pappa»
  | fodder => p = «rav-nahman-b-yitzhak»

def holds (p : Person) (m : Matter) (rains : Nat) :=
  reports p m ∧ match m with
  | vowEnd | olives => 2 ≤ rains
  | path | fodder => rains < 2

theorem joint (r : Nat) :
    (holds «rav-zera» vowEnd r ↔ holds «rav-zevid» olives r) ∧
    (holds «rav-pappa» path r ↔ holds «rav-nahman-b-yitzhak» fodder r) ∧
    (holds «rav-zevid» olives r ↔ ¬ holds «rav-pappa» path r) := by
  simp [holds,reports]

theorem exactly_when (a b : Nat) :
    (holds «rav-nahman-b-yitzhak» fodder a ∧ holds «rav-zevid» olives b) ↔
    a < 2 ∧ 2 ≤ b ∧ a < b := by
  simp [holds,reports]; omega

theorem observation (p : Person) (m : Matter) (h : reports p m) (a b : Nat) :
    (holds p m a ↔ holds p m b) ↔
      (∀ q n, holds q n a ↔ holds q n b) := by
  constructor
  · intro t q n
    simp only [holds,h,true_and] at t
    cases m <;> cases n <;> simp only [holds] at * <;>
      first | exact and_congr_right (fun _ => by omega) | omega
  · exact fun t => t p m

theorem cannot_count :
    ¬ ∃ count : Prop → Nat, ∀ n, count (holds «rav-pappa» path n) = n := by
  rintro ⟨f,h⟩
  have e : holds «rav-pappa» path 0 = holds «rav-pappa» path 1 := by simp [holds,reports]
  have s := congrArg f e
  rw [h,h] at s
  contradiction

-- Replace the actual event by a date as an explicit alternative model.
def byDate (p : Person) (x : RainIntervals.Dates) (d : Nat) :=
  reports p olives ∧ x.middle ≤ d

theorem substitution (x : RainIntervals.Dates) (actual : Nat) :
    (∀ d, byDate «rav-zevid» x d ↔ actual ≤ d) ↔ actual = x.middle := by
  simp only [byDate,reports,true_and]
  constructor
  · intro h; have := h actual; have := h x.middle; omega
  · rintro rfl d; rfl

theorem shifted (a b : RainIntervals.Dates) (k d : Nat)
    (ha : RainIntervals.teaches «rabbi-meir» k a)
    (hb : RainIntervals.teaches «rabbi-yose-b-chalafta» k b) :
    (byDate «rav-zevid» a d ∧ ¬ byDate «rav-zevid» b d) ↔ 7 ≤ d ∧ d < 23 := by
  simp [RainIntervals.teaches,
    show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-meir» ≠ «rabbi-yose-b-chalafta» by decide,
    show «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-yose-b-chalafta» ≠ «rabbi-meir» by decide] at ha hb
  subst a; subst b; simp [byDate,reports]

-- Ordinary gleanings depend on the departure of the last gatherers.
def after (p : Person) (elders followers now : Nat) :=
  (p = «rabbi-yochanan-b-napacha» ∧ elders ≤ now) ∨
  (p = «rabbi-shimon-b-lakish» ∧ followers ≤ now)

theorem field (a b d : Nat) :
    (¬ (after «rabbi-yochanan-b-napacha» a b d ↔ after «rabbi-shimon-b-lakish» a b d)) ↔
    min a b ≤ d ∧ d < max a b := by
  simp [after,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide,
    show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]; omega

theorem no_olive_clock (a b d : Nat) :
    ∃ n, ¬ (after «rabbi-yochanan-b-napacha» a b d ↔ holds «rav-zevid» olives n) := by
  by_cases h : after «rabbi-yochanan-b-napacha» a b d
  · exact ⟨0,by simp [h,holds,reports]⟩
  · exact ⟨2,by simp [h,holds,reports]⟩
end Talmud.SecondRain
