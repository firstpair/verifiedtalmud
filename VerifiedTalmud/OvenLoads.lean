import VerifiedTalmud.Catalog

namespace Talmud.OvenLoads
open Catalog

/- SOURCE: Jerusalem Orlah 2:6:3. Three rounds after Passover.
The household exception mentions an important person or a wedding.
The city exception is for urgent demand. The rural three-day objection
is attributed to Shimon, not Shimon ben Eleazar.
MODELING: Track completed ordinary periods and the consecutive loads
in the current period. The exception addresses a single week or day.
The rural test retains the load requirement and adds a day floor. -/

inductive Setting where | home | city

def qualifies (s : Setting) (prominent wedding urgent : Prop) :=
  match s with
  | .home => prominent ∨ wedding
  | .city => urgent

def accelerated (teacher : Person) (periods loads : Nat) (reason : Prop) :=
  teacher = «rabbi-shimon-b-elazar» ∧ (3 ≤ periods ∨ (reason ∧ 3 ≤ loads))

theorem extraCases (n k : Nat) (reason : Prop) :
    (accelerated «rabbi-shimon-b-elazar» n k reason ∧ n < 3) ↔
      n < 3 ∧ reason ∧ 3 ≤ k := by
  unfold accelerated
  grind

theorem reasonMatters (n k : Nat) :
    (¬ (accelerated «rabbi-shimon-b-elazar» n k True ↔
        accelerated «rabbi-shimon-b-elazar» n k False)) ↔ n < 3 ∧ 3 ≤ k := by
  unfold accelerated
  grind

theorem differentExceptions (k : Nat) (busy important wedding : Prop) (enough : 3 ≤ k) :
    (accelerated «rabbi-shimon-b-elazar» 0 k (qualifies .home important wedding busy) ↔
     accelerated «rabbi-shimon-b-elazar» 0 k (qualifies .city important wedding busy)) ↔
      (important ∨ wedding ↔ busy) := by
  simp [accelerated,qualifies,enough]

def rural (speaker : Person) (days total : Nat) :=
  speaker = «shimon-bar-yochai» ∧ 3 ≤ total ∧ 3 ≤ days

theorem opposite (k : Nat) (enough : 3 ≤ k) :
    accelerated «rabbi-shimon-b-elazar» 0 k True ∧ ¬ rural «shimon-bar-yochai» 1 k := by
  simp [accelerated,rural,enough]

theorem countInsufficient (k : Nat) (h : 3 ≤ k) :
    ¬ ∃ verdict, ∀ d, 1 ≤ d → d ≤ k → (rural «shimon-bar-yochai» d k ↔ verdict) := by
  rintro ⟨v,f⟩
  have yes := (f 3 (by decide) h).mp ⟨rfl,h,Nat.le_refl _⟩
  have no := ((f 1 (by decide) (by omega)).mpr yes).2.2
  omega

theorem onePerDay (d k : Nat) (limit : k ≤ d) :
    rural «shimon-bar-yochai» d k ↔ 3 ≤ k := by
  simp only [rural,eq_self,true_and]
  omega

end Talmud.OvenLoads
