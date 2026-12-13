import VerifiedTalmud.Catalog

/-!
# “From now and after thirty days”

SOURCE: Kiddushin 59b:15–20, 60a:1–4. Rav leaves the wording uncertain.
Shmuel treats it as a condition. In Abaye's three-offer case, Rav's two
possible meanings apply uniformly. The Gemara considers and rejects
choosing the meaning independently for each speaker.

MODELING: Assume accepted declarations, no withdrawals and fulfillment
of conditions. For the three offers take an order of *effective* times
with all declarations before the earliest deferred completion, and the
deferred completions in reverse order. These are explicit hypotheses,
not consequences of the numbers thirty, twenty and ten alone. Priority
in this model is separate from simultaneous partial effect.

SOURCE: Ulla in Kiddushin 60a:4 and Rabbi Abbahu in Venice Jerusalem
Talmud Kiddushin 3:1:10 both report Rabbi Yohanan's hundred-offer case.
In Jerusalem, Rabbi Elazar discusses even an unconditional second offer.
We leave the questioner's catalog identification open. Index Elazar by
the standard unqualified entry. We do not assign this qualification to
the other transmitters.

MODELING: The row of bricks in the Bavli motivates a sequence model:
a declaration can gain a foothold if each predecessor left room. This
tests partial effect, not sole or final betrothal. The Jerusalem model
tests that case only, without deciding what a third proposal after an
unconditional second one could do. No practical ruling is inferred.
-/

namespace Talmud.Betrothal
open Catalog

/-- A second declaration arrives before the first term expires. -/
def unsettled (p : Person) (second finish t : Nat) : Prop :=
  second ≤ t ∧ (p = rav ∨ (p = «shmuel-(amora)» ∧ t < finish))

theorem uncertainty_gap (s f t : Nat) (hs : s < f) :
    (unsettled rav s f t ∧ ¬ unsettled «shmuel-(amora)» s f t) ↔ f ≤ t := by
  simp [unsettled, rav, «shmuel-(amora)»]
  omega

structure Order where
  a : Nat
  b : Nat
  c : Nat
  laterA : Nat
  laterB : Nat
  laterC : Nat
  valid : a < b ∧ b < c ∧ c < laterC ∧ laterC < laterB ∧ laterB < laterA

/-- Compare delays measured from distinct declaration dates. -/
theorem reverse_completion (a b c : Nat) :
    (c + 10 < b + 20 ∧ b + 20 < a + 30) ↔ b < a + 10 ∧ c < b + 10 := by
  omega

theorem dates_matter :
    ∃ a b c : Nat, a < b ∧ b < c ∧ c < a + 30 ∧ c < b + 20 ∧
      b + 20 < a + 30 ∧ b + 20 < c + 10 := by
  exact ⟨0,1,12,by decide⟩

inductive Sense
  | condition | defer
  deriving DecidableEq

def effective (r : Sense) (now later : Nat) :=
  if r = .condition then now else later

def middleWins (o : Order) (x y z : Sense) : Prop :=
  effective y o.b o.laterB < effective x o.a o.laterA ∧
  effective y o.b o.laterB < effective z o.c o.laterC

theorem mixed_iff (o : Order) (x y z : Sense) :
    middleWins o x y z ↔ x = .defer ∧ y = .condition := by
  have := o.valid
  cases x <;> cases y <;> cases z <;> simp [middleWins, effective] <;> omega

def reading (interpreter teacher : Person) (x y z : Sense) : Prop :=
  interpreter = abaye ∧ teacher = rav ∧ x = y ∧ y = z

theorem excluded_middle (o : Order) (x y z : Sense) (h : reading abaye rav x y z) :
    ¬ middleWins o x y z := by
  rw [mixed_iff]
  unfold reading at h
  grind

theorem mixed_counterexample (o : Order) :
    ∃ x y z, middleWins o x y z ∧ ¬ reading abaye rav x y z := by
  exact ⟨.defer,.condition,.defer,(mixed_iff _ _ _ _).mpr ⟨rfl,rfl⟩,by simp [reading]⟩

theorem opposite_endpoints (o : Order) (x y z : Sense) (h : reading abaye rav x y z) :
    let first := effective x o.a o.laterA
    let middle := effective y o.b o.laterB
    let last := effective z o.c o.laterC
    (first < middle ∧ middle < last) ∨ (last < middle ∧ middle < first) := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  have := o.valid
  cases x <;> simp [effective] <;> omega

/-- Indices start at zero. A true flag means the declaration leaves room. -/
def foothold (room : Nat → Bool) (i : Nat) : Prop :=
  ∀ k, k < i → room k = true

def series (reporter teacher : Person) (room : Nat → Bool) (n : Nat) : Prop :=
  (reporter = ulla ∨ reporter = «rabbi-abahu») ∧
    teacher = «rabbi-yochanan-b-napacha» ∧ ∀ i, i < n → foothold room i

theorem last_test (room : Nat → Bool) (n : Nat) :
    series ulla «rabbi-yochanan-b-napacha» room (n+1) ↔ foothold room n := by
  constructor
  · exact fun h => h.2.2 n (by omega)
  · intro h
    exact ⟨Or.inl rfl,rfl,fun i hi k hk => h k (by omega)⟩

theorem hundred (room : Nat → Bool) :
    series «rabbi-abahu» «rabbi-yochanan-b-napacha» room 100 ↔
      ∀ i, i < 99 → room i = true := by
  change _ ↔ foothold room 99
  rw [← last_test]
  simp [series]

theorem final_flag (a b : Nat → Bool) (h : ∀ i, i < 99 → a i = b i) :
    series «rabbi-abahu» «rabbi-yochanan-b-napacha» a 100 ↔
    series ulla «rabbi-yochanan-b-napacha» b 100 := by
  rw [hundred, show 100 = 99 + 1 by decide, last_test]
  unfold foothold
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

def secondCase (reader : Person) (room : Nat → Bool) : Prop :=
  reader = «rabbi-elazar-b-pedat» ∧ room 0 = true ∧ room 1 = false

theorem unconditional_second (room : Nat → Bool)
    (h : secondCase «rabbi-elazar-b-pedat» room) :
    foothold room 0 ∧ foothold room 1 ∧ ¬ (∀ i, i < 2 → room i = true) := by
  refine ⟨fun k hk => by omega, ?_, ?_⟩
  · intro k hk
    rw [show k = 0 by omega]
    exact h.2.1
  · intro all
    have := all 1 (by decide)
    simp [h.2.2] at this

end Talmud.Betrothal
