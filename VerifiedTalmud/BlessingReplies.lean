import VerifiedTalmud.Catalog

namespace Talmud.BlessingReplies
open Catalog
set_option autoImplicit false

/-! Sotah 40a:2–5,11–12. Keep the timing of the verses,
the number of verses and whether to speak separate. The
thanksgiving response is a different prayer. -/
inductive Timing where | between | name
def source : Timing → Person
  | .between => «rav-yosef-b-chiyya»
  | .name => «rav-sheshet»

inductive Amount where | matching | allThree
  deriving DecidableEq

def utterances (s : Amount) (occasions : Nat) :=
  if s = .matching then occasions else 3 * occasions

theorem distinguish_count (n : Nat) :
    (∀ a b, utterances a n = utterances b n → a = b) ↔ 0 < n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact (by decide : Amount.matching ≠ .allThree)
      (h .matching .allThree (by simp [utterances]; omega))
  · intro h a b
    cases a <;> cases b <;> simp [utterances] <;> omega

/-- The same number of occasions need not identify their timing. -/
theorem cannot_recover_timing (n : Nat) (s : Amount) :
    ¬ ∃ infer : Nat → Person, ∀ t, infer (utterances s n) = source t := by
  rintro ⟨f,h⟩
  exact (by decide : «rav-yosef-b-chiyya» ≠ «rav-sheshet»)
    ((h .between).symm.trans (h .name))

inductive Phase where | before | after

def recites (p : Person) (t : Phase) :=
  p = «rabbi-abahu» ∧ t = .before

theorem imitation (t : Phase) :
    (recites «rabbi-abahu» t ↔ recites «rabbi-abba-from-acre» t) ↔ t = .after := by
  cases t <;> simp [recites,«rabbi-abahu»,«rabbi-abba-from-acre»]

/-- Compare the observed silence with a location-limited rule.
No rationale is inferred from the observation by itself. -/
def silent (view : Person) (temple : Prop) :=
  view = «rabbi-hanina-b-pappa» ∨
  (view = «rabbi-chiyya-b-abba» ∧ ¬ temple)

theorem common_silence (temple : Prop) :
    (silent «rabbi-hanina-b-pappa» temple ∧ silent «rabbi-chiyya-b-abba» temple) ↔ ¬ temple := by
  simp [silent,«rabbi-hanina-b-pappa»,«rabbi-chiyya-b-abba»]

inductive Version where | rav | shmuel | creator | life | closing
def attributed : Version → Person
  | .rav => «rav»
  | .shmuel => «shmuel-(amora)»
  | .creator | .life => «rebbi-simai»
  | .closing => «rav-aha-b-yaakov»

theorem author_not_key :
    ¬ ∃ recover : Person → Version, ∀ x, recover (attributed x) = x := by
  rintro ⟨recover,h⟩
  have a : Version.creator = .life := (h .creator).symm.trans (h .life)
  contradiction

/-- One contribution per formulation in the interpretation
of Rav Pappa's instruction. -/
theorem no_omission (includeVersion : Version → Prop)
    (others : ∀ x, attributed x ≠ «rebbi-simai» → includeVersion x) :
    (∀ x, includeVersion x) ↔ includeVersion .creator ∧ includeVersion .life := by
  constructor
  · exact fun h => ⟨h _,h _⟩
  · rintro ⟨a,b⟩ x
    cases x <;> first | assumption | exact others _ (by decide)

end Talmud.BlessingReplies
