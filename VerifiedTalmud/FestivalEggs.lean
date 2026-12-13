import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:1:1–3,9–11.
MODEL: Do not decide exact half-emergence. On adjacent sacred days
compare the two reported Sepphoris instructions with the independent
mustard case. The single-sanctity objection is modeled as a consistency
test on an attempted uniform explanation, not a solution.
-/

namespace Talmud.FestivalEggs
open Catalog

/-- 'before' and 'after' are portions of the same egg on a common scale. -/
def common (before after : Nat) := 2*before > before + after

theorem clearMajority (a b : Nat) : common a b ↔ b < a := by
  unfold common
  omega

theorem unassigned (a b : Nat) : (¬ common a b ∧ ¬ common b a) ↔ a = b := by
  simp [clearMajority]
  omega

/-- Day-two egg, trade in spontaneous mustard. Follow note 49
    for the two directions. -/
abbrev instructions (teacher : Person) (egg mustard : Bool) : Prop :=
  (teacher = «rabbi-chanina-b-chama» ∧ egg = false ∧ mustard = true) ∨
  (teacher = «rabbi-yochanan-b-napacha» ∧ egg = true ∧ mustard = false)

def report (reporter source first second : Person) (a b c d : Bool) : Prop :=
  reporter = «rebbi-abba-b-zamina» ∧ source = «rebbi-josadaq» ∧
  instructions first a b ∧ instructions second c d

theorem noOrdering (a b c d : Bool)
    (h : report «rebbi-abba-b-zamina» «rebbi-josadaq» «rabbi-chanina-b-chama»
      «rabbi-yochanan-b-napacha» a b c d) :
    ¬ ((a = true → c = true) ∧ (b = true → d = true)) ∧
    ¬ ((c = true → a = true) ∧ (d = true → b = true)) := by
  simp [report,instructions,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»] at h
  rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  decide

theorem reconstruct (x : Person) (a b : Bool) (h : instructions x a b) :
    (x = «rabbi-chanina-b-chama» ↔ a = false) ∧
    (x = «rabbi-yochanan-b-napacha» ↔ b = false) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

abbrev wick (teacher : Person) (useAgain : Bool) : Prop :=
  ((teacher = «rav» ∨ teacher = «rabbi-chanina-b-chama») ∧ useAgain = false) ∨
  (teacher = «rabbi-yochanan-b-napacha» ∧ useAgain = true)

theorem analogicalFit (a b w : Bool) :
    (∀ t, instructions t a b → wick t w) ↔ (a ≠ b → a = w) := by
  constructor
  · intro h e
    cases a <;> cases b
    · contradiction
    · have := h «rabbi-chanina-b-chama» (by decide)
      cases w <;> simp_all [wick,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»]
    · have := h «rabbi-yochanan-b-napacha» (by decide)
      cases w <;> simp_all [wick,«rav»,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»]
    · contradiction
  · rintro h t (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rw [← h (by decide)]
      decide
    · rw [← h (by decide)]
      decide

/-- Rav Ḥisda tests a theory that one Boolean separation parameter
    determines both day-two independence and the reuse of the wick. -/
def singleTheory (critic reporter teacher : Person) (separate : Bool) : Prop :=
  critic = «rav-chisda» ∧ reporter = «rav-huna» ∧ teacher = «rav» ∧
  separate = true ∧ wick teacher separate

theorem inconsistency :
    ¬ ∃ b, singleTheory «rav-chisda» «rav-huna» «rav» b := by
  unfold singleTheory
  decide

theorem splitContexts :
    ∃ eruv fuel : Bool, eruv = true ∧ wick «rav» fuel ∧ eruv ≠ fuel := by
  exact ⟨true,false,by decide⟩

end Talmud.FestivalEggs
