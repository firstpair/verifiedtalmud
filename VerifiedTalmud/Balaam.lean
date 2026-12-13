import VerifiedTalmud.Catalog

/-!
# Berakhot 7a:7–18 and Avodah Zarah 4a:19–4b:7

MODELING: compare the readings as transmitted. Timing is internal to
the narrative. No assumption about astronomical or biological facts.
-/

namespace Talmud.Balaam
open Catalog
set_option autoImplicit false

inductive Witness where
  | berakhot | avodah
  deriving DecidableEq

/-- SOURCE: fractions of an hour at Berakhot 7a:8 and Avodah Zarah
4a:19. Neither number is attributed to Balaam or to the speakers
of the separate comparison with pronouncing the word rega. -/
def measure (v : Witness) (hour moment : Nat) : Prop :=
  hour = (match v with | .berakhot => 58888 | .avodah => 53848) * moment

theorem two_lengths (hour b a : Nat) (pos : 0 < hour)
    (hb : measure .berakhot hour b) (ha : measure .avodah hour a) :
    0 < b ∧ b < a ∧ 7361 * b = 6731 * a := by
  simp [measure] at hb ha
  omega

theorem common_scale (hour b a : Nat) :
    (measure .berakhot hour b ∧ measure .avodah hour a) ↔
      ∃ k : Nat, hour = 396375128*k ∧ b = 6731*k ∧ a = 7361*k := by
  simp only [measure]
  constructor
  · rintro ⟨h1,h2⟩
    -- Bézout identity: 203 * 7361 - 222 * 6731 = 1.
    refine ⟨203*a - 222*b, ?_⟩
    omega
  · rintro ⟨k,rfl,rfl,rfl⟩
    omega

/-- DISPUTE: alternative attributions of the oral comparison in
Berakhot 7a:14 and Avodah Zarah 4b:6, retained separately. -/
def wordReport (v : Witness) (p : Person) : Prop :=
  match v with
  | .berakhot => p = «rabbi-avin-(ravin)» ∨ p = «rabbi-avina»
  | .avodah => p = «amemar» ∨ p = «ravina-(i)»

theorem no_shared_speaker (p : Person) :
    (wordReport .berakhot p → p ≠ «amemar» ∧ p ≠ «ravina-(i)») ∧
    (wordReport .avodah p → p ≠ «rabbi-avin-(ravin)» ∧ p ≠ «rabbi-avina») := by
  constructor <;> rintro (rfl | rfl) <;> decide

/-- MODELING: test a hypothetical harmonization equating the duration
of a single utterance exactly to both numerical fractions. -/
theorem word_not_a_common_clock (hour spoken : Nat) (pos : 0 < hour) :
    ¬ (measure .berakhot hour spoken ∧ measure .avodah hour spoken) := by
  rintro ⟨hb,ha⟩
  exact Nat.lt_irrefl spoken (two_lengths hour spoken spoken pos hb ha).2.1

/-- SOURCE: the reading of Numbers 24:16 concerns exact recognition
of an occurrence. Recognition does not supply the event. -/
def expert (p : Person) : Prop := p = «balaam»

def canIdentify (p : Person) (time : Option Nat) : Prop :=
  expert p ∧ ∃ t, time = some t

/-- SOURCE: Rabbi Elazar's interpretation of Micah 6:5. The predicate
'during' marks just the days of the episode, not Balak's entire reign. -/
def restraint (teacher prophet king : Person) (during : Nat → Prop)
    (event : Nat → Option Nat) : Prop :=
  teacher = «rabbi-elazar-b-pedat» ∧ prophet = «micah» ∧ king = «balaq» ∧
  ∀ d, during d → event d = none

theorem expertise_without_occurrence (during : Nat → Prop) (event : Nat → Option Nat)
    (h : restraint «rabbi-elazar-b-pedat» «micah» «balaq» during event) :
    expert «balaam» ∧ ¬ ∃ d, during d ∧ canIdentify «balaam» (event d) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨d,hd,_,t,ht⟩
  rw [h.2.2.2 d hd] at ht
  contradiction

theorem ordinary_days (during : Nat → Prop) (event : Nat → Option Nat)
    (h : restraint «rabbi-elazar-b-pedat» «micah» «balaq» during event)
    (ordinary : ∀ d, ¬ during d → ∃ t, event d = some t) (p : Person) (d : Nat) :
    canIdentify p (event d) ↔ p = «balaam» ∧ ¬ during d := by
  constructor
  · rintro ⟨hp, t, ht⟩
    refine ⟨hp, fun hd => ?_⟩
    rw [h.2.2.2 d hd] at ht
    contradiction
  · exact fun ⟨hp,hd⟩ => ⟨hp, ordinary d hd⟩

theorem daily_needs_qualification (during : Nat → Prop) (event : Nat → Option Nat)
    (h : restraint «rabbi-elazar-b-pedat» «micah» «balaq» during event)
    (existsDay : ∃ d, during d) : ¬ ∀ d, ∃ t, event d = some t := by
  rintro daily
  obtain ⟨d,hd⟩ := existsDay
  obtain ⟨t,ht⟩ := daily d
  rw [h.2.2.2 d hd] at ht
  contradiction

/-- SOURCE: Abaye's statement with the ensuing clarification.
Compare only the written conditions. An omitted detail is left open.
The first three hours are modeled by elapsed time from zero. -/
structure Observation where
  elapsed : Nat
  white : Bool
  redStreaks : Bool
  oneLeg : Bool

def description (v : Witness) (teacher : Person) (hour : Nat) (o : Observation) : Prop :=
  teacher = «abaye» ∧ o.elapsed < 3*hour ∧ o.white = true ∧ o.redStreaks = false ∧
    (v = .berakhot → o.oneLeg = true)

theorem extra_detail (hour : Nat) (o : Observation) :
    (description .avodah «abaye» hour o ∧ ¬ description .berakhot «abaye» hour o) ↔
      o.elapsed < 3*hour ∧ o.white = true ∧ o.redStreaks = false ∧ o.oneLeg = false := by
  simp [description]
  grind

theorem streaks_matter (v : Witness) (hour elapsed : Nat) (early : elapsed < 3*hour) :
    ¬ ∃ test : Bool → Bool → Prop, ∀ white red leg,
      test white leg ↔ description v «abaye» hour ⟨elapsed,white,red,leg⟩ := by
  rintro ⟨test,h⟩
  have yes := h true false true
  have no := h true true true
  simp [description,early] at yes no
  exact no yes

end Talmud.Balaam
