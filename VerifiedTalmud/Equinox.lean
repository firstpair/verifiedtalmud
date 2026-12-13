import VerifiedTalmud.Rain
/-! Taanit 10a:11–15. Keep the pilgrimage calendar and the seasonal
day count distinct. A sign can name the threshold day without saying
which side includes it. The wood delivery is hypothetical evidence. -/
namespace Talmud.Equinox
open Catalog

def milestone (authority : Person) (d : Nat) :=
  authority = «hananyah» ∧ d = 60

def boundary (p : Person) (first : Nat) :=
  ∃ d, milestone «hananyah» d ∧
    (((p = «rav» ∨ p = «rav-pappa») ∧ first = d) ∨
     (p = «shmuel-(amora)» ∧ first = d+1))

def asks (p : Person) (n : Nat) := ∃ first, boundary p first ∧ first ≤ n

theorem options (p : Person) (k : Nat) :
    boundary p k ↔ ((p = «rav» ∨ p = «rav-pappa») ∧ k = 60) ∨
      (p = «shmuel-(amora)» ∧ k = 61) := by simp [boundary,milestone]

theorem calendar (d : Nat) :
    (asks «rav» d ↔ 60 ≤ d) ∧ (asks «shmuel-(amora)» d ↔ 61 ≤ d) ∧
    (asks «rav-pappa» d ↔ 60 ≤ d) := by
  simp [asks,options,show «rav» ≠ «shmuel-(amora)» by decide,
    show «shmuel-(amora)» ≠ «rav» by decide,
    show «shmuel-(amora)» ≠ «rav-pappa» by decide,
    show «rav-pappa» ≠ «shmuel-(amora)» by decide]

theorem dispute (d : Nat) :
    (asks «rav» d ∧ ¬ asks «shmuel-(amora)» d) ↔ d = 60 := by
  rw [(calendar d).1,(calendar d).2.1]; omega

theorem adopted (p : Person) :
    (∀ d, asks p d ↔ asks «rav-pappa» d) ↔ p = «rav» ∨ p = «rav-pappa» := by
  constructor
  · intro h
    obtain ⟨k,hk,hd⟩ := (h 60).mpr ((calendar 60).2.2.mpr (by decide))
    rcases (options p k).mp hk with ⟨x,_⟩|⟨_,e⟩
    · exact x
    · omega
  · rintro (rfl|rfl) d
    · rw [(calendar d).1,(calendar d).2.2]
    · rfl

def sign (house : Person) (delivery day : Nat) :=
  house = «tavut-the-bird-hunter» ∧ delivery ≤ day

theorem same_measure (k : Nat) :
    (∀ d, sign «tavut-the-bird-hunter» k d ↔ asks «shmuel-(amora)» d) ↔ k = 61 := by
  simp only [sign,(calendar _).2.1,true_and]
  constructor
  · intro h; have := h k; have := h 61; omega
  · rintro rfl d; rfl

theorem sign_not_milestone (k : Nat) (h : milestone «hananyah» k) :
    (∀ d, sign «tavut-the-bird-hunter» k d ↔ asks «rav» d) ∧
    ¬ (∀ d, sign «tavut-the-bird-hunter» k d ↔ asks «shmuel-(amora)» d) := by
  rw [same_measure]
  rcases h with ⟨_,rfl⟩
  simp [sign,(calendar _).1]

theorem sample (days : Nat → Prop) :
    (∀ d, days d → (asks «shmuel-(amora)» d ↔ asks «rav-pappa» d)) ↔ ¬ days 60 := by
  simp only [(calendar _).2.1,(calendar _).2.2]
  constructor
  · intro h h60; have := h 60 h60; omega
  · intro h d hd; have : d ≠ 60 := fun e => h (e ▸ hd); omega

-- Treat the fifteenth day since the festival as the seventh of the month,
-- as stated. A traveler needing n days can arrive if elapsed time ≥ n.
def arrived (travel day : Nat) := travel ≤ day + 8

theorem pilgrim (day : Nat) (h : 1 ≤ day ∧ day ≤ 30) :
    Rain.requestBegan (some «rabban-gamliel») (.marcheshvan day h) ↔
    arrived 15 day := by
  change Rain.requestBegan (some Person.gamliel) _ ↔ _
  simp [Rain.requestBegan,arrived]

theorem exposed (day : Nat) (h : 1 ≤ day ∧ day ≤ 30) :
    (Rain.requestBegan none (.marcheshvan day h) ∧ ¬ arrived 15 day) ↔
    11 ≤ day+8 ∧ day+8 < 15 := by
  rw [← pilgrim day h]
  change (Rain.requestBegan none _ ∧ ¬ Rain.requestBegan (some Person.gamliel) _) ↔ _
  rw [Rain.request_gap day h]; omega

theorem longer_journey (n : Nat) :
    (¬ arrived n 3 ∧ arrived n 7) ↔ 12 ≤ n ∧ n ≤ 15 := by unfold arrived; omega
end Talmud.Equinox
