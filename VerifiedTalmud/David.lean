import VerifiedTalmud.Catalog

/-!
# King David and the watches of the night, Berakhot 3b:10–16

SOURCE: The argument reads Psalms 119:62 and 119:148 together. Midnight is
the reference point for the comparison. The subsequent discussion of what
David was doing before midnight (3b:20 onward) remains a separate question.
DISPUTE: Rabbi Yehuda HaNasi counts four watches and Rabbi Natan three.
MODELING: twelve equal hours in the night. Following the passage's six plus
two arithmetic, the first two daylight hours use the same unit. We compute
durations in watch lengths, without extending the night past dawn.
-/

namespace Talmud.David
open Catalog

structure Clock where
  ticks : Nat
  positive : 0 < ticks

inductive Division | four | three
  deriving DecidableEq

def speaker : Division → Person
  | .four => «rabi»
  | .three => «rabbi-natan-habavli»

def watch (c : Clock) : Division → Nat
  | .four => 3 * c.ticks
  | .three => 4 * c.ticks

def count : Division → Nat
  | .four => 4
  | .three => 3

theorem same_night (c : Clock) (s : Division) :
    count s * watch c s = 12 * c.ticks := by
  cases s <;> simp only [count, watch] <;> omega

/-- The argument concerns David. The offset is measured from dawn. -/
def span (subject : Person) (c : Clock) (afterDawn duration : Nat) : Prop :=
  subject = «king-david» ∧ duration = 6 * c.ticks + afterDawn

/-- Count half-watches to avoid rounding Rav Ashi's reading. -/
def measures (subject : Person) (c : Clock) (s : Division)
    (afterDawn halves : Nat) : Prop :=
  subject = «king-david» ∧ 2 * (6 * c.ticks + afterDawn) = halves * watch c s

/-- Any equal division with two watches from midnight to dawn has four
watches in the whole night, even before restricting to the two opinions. -/
theorem four_forced (c : Clock) (watches duration : Nat)
    (partition : watches * duration = 12 * c.ticks)
    (halfNight : span «king-david» c 0 (2 * duration)) : watches = 4 := by
  have := c.positive
  have he := halfNight.2
  have pos : 0 < duration := by omega
  apply Nat.eq_of_mul_eq_mul_right pos
  omega

/-- The printed chain in 3b:14, in transmission order from the reporter.
This records the printed reading, without deciding between manuscript variants. -/
def printedChain : List Person :=
  [«rabbi-zerika», «rabbi-ammi», «rabbi-yehoshua-b-levi»]

theorem printed_argument (c : Clock) :
    printedChain = [«rabbi-zerika», «rabbi-ammi», «rabbi-yehoshua-b-levi»] ∧
    ∀ s, measures «king-david» c s 0 4 ↔ speaker s = «rabi» := by
  refine ⟨rfl, ?_⟩
  have hp := c.positive
  have ne : «rabbi-natan-habavli» ≠ «rabi» := by decide
  intro s
  cases s <;> simp [measures, watch, speaker, ne] <;> omega

/-- At midnight, two complete watches are over in the four-watch division.
In the three-watch division the first is over and the second is in progress. -/
theorem midnight_boundary (c : Clock) :
    let midnight := 6 * c.ticks
    measures «king-david» c .four 0 4 ∧
    midnight = 2 * watch c .four ∧
    watch c .three < midnight ∧ midnight < 2 * watch c .three := by
  have := c.positive
  simp [measures, watch]
  omega

/-- SOURCE: the Gemara's answer for Rabbi Natan appeals to Rabbi Yehoshua's
observation about kings rising in the third hour. This is distinct from the
statement transmitted in the name of Rabbi Yehoshua ben Levi in 3b:14. -/
def royalComparison : Person := «rabbi-yehoshua-b-hananyah»

theorem royal_offset (c : Clock) (extra : Nat) :
    royalComparison = «rabbi-yehoshua-b-hananyah» ∧
    ∀ s, speaker s = «rabbi-natan-habavli» →
      (measures «king-david» c s extra 4 ↔ extra = 2 * c.ticks) := by
  refine ⟨rfl, ?_⟩
  intro s h
  cases s with
  | four => exact False.elim ((by decide : «rabi» ≠ «rabbi-natan-habavli») h)
  | three => simp [measures, watch]; omega

theorem distinct_endpoints (c : Clock) (extra : Nat) :
    ¬ (measures «king-david» c .four extra 4 ∧ measures «king-david» c .three extra 4) := by
  have := c.positive
  simp only [measures, watch]
  omega

/-- SOURCE: Rav Ashi accepts a watch and a half as a plural in this passage.
The relation encodes just this example and the earlier two-watch reading,
without imposing a general rule about the grammar of plurals. -/
def acceptedPlural (interpreter : Person) (halves : Nat) : Prop :=
  halves = 4 ∨ (interpreter = «rav-ashi» ∧ halves = 3)

theorem ashi_at_dawn (c : Clock) :
    ∃ n, measures «king-david» c .three 0 n ∧
      acceptedPlural «rav-ashi» n ∧ n < 4 := by
  refine ⟨3, ⟨rfl, ?_⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  simp only [watch]
  omega

theorem ashi_or_royal (c : Clock) (extra : Nat) :
    (∃ n, measures «king-david» c .three extra n ∧ acceptedPlural «rav-ashi» n) ↔
    extra = 0 ∨ extra = 2 * c.ticks := by
  constructor
  · rintro ⟨n, h, rfl | ⟨_, rfl⟩⟩
    · exact Or.inr (((royal_offset c extra).2 .three rfl).mp h)
    · simp only [measures, watch] at h
      omega
  · rintro (rfl | h)
    · obtain ⟨n, hm, ha, _⟩ := ashi_at_dawn c
      exact ⟨n, hm, ha⟩
    · exact ⟨4, ((royal_offset c extra).2 .three rfl).mpr h, Or.inl rfl⟩

end Talmud.David
