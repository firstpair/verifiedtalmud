import VerifiedTalmud.Catalog

/-!
# Dating Job in Bava Batra 15a:11–15b:6

MODELING: Finite candidate sets contain only alternatives in the
particular exchange. A surviving parallel is evidence within that
interpretation. It establishes no historical date. The person Job of
Uz is distinct from the work bearing his name.
-/

namespace Talmud.Job
open Catalog

/-- The four parallels raised on 15a:11–13. The discussion groups
Joseph's איפה with אפוא despite their different spellings and senses. -/
def parallels (subject : Person) : List Person :=
  if subject = «job-of-uz» then [moses, isaac, jacob, joseph] else []

def sameSpelling (p : Person) : Bool := p != joseph

/-- In the reply the additional link to the inscriber is supplied
only for Moses, via Deuteronomy 33:21. -/
def inscriber (p : Person) : Bool := p == moses

theorem lexical_objection :
    parallels «job-of-uz» = [moses, isaac, jacob, joseph] ∧
    (parallels «job-of-uz»).Nodup := by decide

theorem spelling_insufficient :
    (parallels «job-of-uz»).filter sameSpelling = [moses, isaac, jacob] ∧
    joseph ∈ parallels «job-of-uz» := by decide

theorem second_clue (p : Person) :
    (p ∈ parallels «job-of-uz» ∧ inscriber p = true) ↔ p = moses := by
  simp [inscriber, parallels]
  grind

/-! ## The royal comparison on 15b:6. Two searches are cited.
The reply matches the breadth of the phrase in Job 42:15. -/

def royalCandidates (speaker subject : Person) : List Person :=
  if speaker = «rabbi-yehoshua-b-korha» ∧ subject = «job-of-uz»
  then [ahasuerus, «king-david»] else []

inductive Scope where
  | israel | allTheLand
  deriving DecidableEq

def search (ruler : Person) (scope : Scope) : Prop :=
  (ruler = ahasuerus ∧ scope = .allTheLand) ∨
  (ruler = «king-david» ∧ scope = .israel)

theorem two_searches :
    royalCandidates «rabbi-yehoshua-b-korha» «job-of-uz» = [ahasuerus, «king-david»] ∧
    (∃ s, search ahasuerus s) ∧ (∃ s, search «king-david» s) := by
  exact ⟨rfl,⟨_,.inl ⟨rfl,rfl⟩⟩,⟨_,.inr ⟨rfl,rfl⟩⟩⟩

theorem geographic_reply (p : Person) :
    (p ∈ royalCandidates «rabbi-yehoshua-b-korha» «job-of-uz» ∧ search p .allTheLand)
      ↔ p = ahasuerus := by
  have h : royalCandidates «rabbi-yehoshua-b-korha» «job-of-uz» =
      [ahasuerus, «king-david»] := two_searches.1
  simp [h, search]
  grind

/-! ## Duration and historical position, 15a:17 and 15b:1

Compare a later lifetime with an earlier stay. The
returnee proposal is represented only by the chronological constraint
needed here, not by dates for the return or the study house.
-/

structure Span where
  start : Nat
  length : Nat

def finish (s : Span) := s.start + s.length

def later (one two subject : Person) (egypt life : Span) : Prop :=
  one = «rabbi-yochanan-b-napacha» ∧ two = «rabbi-elazar-b-pedat» ∧
  subject = «job-of-uz» ∧ finish egypt < life.start

theorem literal_conflict (a b : Span)
    (h : later «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» «job-of-uz» a b) :
    a.start ≠ b.start ∧ finish a ≠ finish b := by
  unfold later finish at *
  omega

theorem duration_compatible (a : Span) (wait : Nat) :
    ∃ b, later «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» «job-of-uz» a b ∧
         b.length = a.length ∧ b.start = finish a + wait + 1 := by
  exact ⟨⟨finish a + wait + 1, a.length⟩, ⟨rfl,rfl,rfl,by simp; omega⟩, rfl, rfl⟩

theorem duration_iff_shift (a b : Span)
    (h : later «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» «job-of-uz» a b) :
    a.length = b.length ↔ finish b - finish a = b.start - a.start := by
  unfold later finish at *
  omega

/-! ## The counterexample concerning audience, 15b:2–3.
Balaam's father is identified by relationship. The argument uses
Elihu as a counterexample. It leaves Job's own identity open. -/

inductive Entry where
  | named (p : Person)
  | fatherOf (p : Person)
  deriving DecidableEq
open Entry

def toNations : List Entry :=
  [named balaam, fatherOf balaam, named «job-of-uz», named «eliphaz-(friend-of-job)»,
    named bildad, named tsofar, named elihu]

theorem seven_entries :
    toNations.length = 7 ∧ toNations.Nodup ∧
    [named «job-of-uz»,named «eliphaz-(friend-of-job)»,named bildad,named tsofar,named elihu]
      = toNations.drop 2 := by decide

theorem audience_not_origin (isIsraelite : Person → Prop) (h : isIsraelite elihu) :
    ¬ (∀ p, named p ∈ toNations → ¬ isIsraelite p) := by
  exact fun all => all elihu (by decide) h

theorem job_undetermined (answer : Prop) :
    ∃ isIsraelite : Person → Prop, isIsraelite elihu ∧
      named «job-of-uz» ∈ toNations ∧ (isIsraelite «job-of-uz» ↔ answer) := by
  refine ⟨fun p => p = elihu ∨ answer, Or.inl rfl, by decide, ?_⟩
  simp [show «job-of-uz» ≠ elihu by decide]

end Talmud.Job
