import VerifiedTalmud.HeavenlyVoice

/-! SOURCE: Jerusalem Sotah 9:16:3–4 alongside 9:13:4.
The earlier report has one candidate inferred at each gathering.
In the report through Yaakov bar Idi the voice identifies one of two.
Interpret the numerals as exact, and distinguish identifying the second
person from hearing the first named. Do not identify the events in time. -/
namespace Talmud.TwoElders
open Catalog HeavenlyVoice

def spoken : Place → Person
  | .jericho => hillel
  | .yavne => «shmuel-the-little»

def inferred : Place → Person
  | .jericho => «shmuel-the-little»
  | .yavne => «rabbi-eliezer-b-hyrcanus»

def candidates (t : Place) (p : Person) := p = spoken t ∨ p = inferred t

theorem continuity (t : Place) :
    spoken t = recognized t ∧ inferred t ≠ recognized t := by
  cases t <;> decide

theorem extra (t : Place) (p : Person) :
    (candidates t p ∧ p ≠ recognized t) ↔ p = inferred t := by
  rw [← (continuity t).1]
  have d : inferred t ≠ spoken t := (continuity t).1.symm ▸ (continuity t).2
  exact ⟨fun h => h.1.resolve_left h.2, fun e => ⟨.inr e, e.symm ▸ d⟩⟩

theorem intersection (p : Person) :
    (candidates .jericho p ∧ candidates .yavne p) ↔ p = «shmuel-the-little» := by
  constructor
  · rintro ⟨rfl|rfl,h⟩
    · rcases h with h|h
      · exact False.elim ((by decide : hillel ≠ «shmuel-the-little») h)
      · exact False.elim ((by decide : hillel ≠ «rabbi-eliezer-b-hyrcanus») h)
    · rfl
  · rintro rfl
    exact ⟨.inr rfl,.inl rfl⟩

theorem difference (p : Person) :
    (candidates .jericho p ∧ ¬ candidates .yavne p ↔ p = hillel) ∧
    (candidates .yavne p ∧ ¬ candidates .jericho p ↔ p = «rabbi-eliezer-b-hyrcanus») := by
  have a : hillel ≠ «shmuel-the-little» := by decide
  have b : hillel ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  have c : «shmuel-the-little» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp only [candidates,spoken,inferred]
  grind

theorem confirmed (p : Person) :
    (p = inferred .jericho ∧ p = spoken .yavne) ↔ p = «shmuel-the-little» := by
  simp [inferred,spoken]

theorem not_single : ¬declaration candidates := by
  intro h
  obtain ⟨_,_,one⟩ := h .jericho
  exact (by decide : hillel ≠ «shmuel-the-little»)
    ((one _ (.inl rfl)).trans (one _ (.inr rfl)).symm)

/-- Leave all possible unnamed candidates open. Exactly two is
expressed relative to the named candidate, without using either
of the elders' conclusions as an axiom. -/
def two (fit : Place → Person → Prop) :=
  ∀ t, fit t (spoken t) ∧
    ∃ q, q ≠ spoken t ∧ ∀ p, fit t p ↔ p = spoken t ∨ p = q

theorem recover (fit : Place → Person → Prop) (h : two fit) :
    (∀ t, fit t (inferred t)) ↔ ∀ t p, fit t p ↔ candidates t p := by
  constructor
  · intro seen t p
    obtain ⟨_,q,_,only⟩ := h t
    have d : inferred t ≠ spoken t := by cases t <;> decide
    have eq := ((only _).mp (seen t)).resolve_left d
    unfold candidates
    rw [eq]
    exact only p
  · exact fun r t => (r t _).mpr (.inr rfl)

theorem first_announcement_open :
    ∃ fit, two fit ∧ ¬fit .jericho «shmuel-the-little» := by
  let other := «rabbi-eliezer-b-hyrcanus»
  refine ⟨fun t p => p = spoken t ∨ p = other, fun t => ⟨.inl rfl,other,?_,fun _ => Iff.rfl⟩,?_⟩
  · cases t <;> decide
  · decide

/-- In the variant "what his teacher saw", test the reading that the
same visitor was envisaged. No claim about an actual visitation. -/
def chair (same : Bool) (host guest : Person) :=
  (host = «rabban-yochanan-b-zakkai» ∧ guest = hezekiah) ∨
  (host = «rabbi-eliezer-b-hyrcanus» ∧ guest =
    if same then hezekiah else «rabban-yochanan-b-zakkai»)

theorem shared_guest (same : Bool) (p : Person) :
    (chair same «rabbi-eliezer-b-hyrcanus» p ∧ chair same «rabban-yochanan-b-zakkai» p) ↔
    same = true ∧ p = hezekiah := by
  have a : «rabbi-eliezer-b-hyrcanus» ≠ «rabban-yochanan-b-zakkai» := by decide
  have b : «rabban-yochanan-b-zakkai» ≠ hezekiah := by decide
  cases same <;> simp [chair,a,Ne.symm a] <;> grind

theorem succession (same : Bool) :
    (∃ p, chair same «rabbi-eliezer-b-hyrcanus» p ∧ chair same p hezekiah) ↔
      same = false := by
  have a : «rabbi-eliezer-b-hyrcanus» ≠ «rabban-yochanan-b-zakkai» := by decide
  have b : hezekiah ≠ «rabban-yochanan-b-zakkai» := by decide
  have c : hezekiah ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  cases same <;> simp [chair,a,b,c]

end Talmud.TwoElders
