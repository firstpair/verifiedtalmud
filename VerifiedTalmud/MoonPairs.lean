import VerifiedTalmud.Catalog

namespace Talmud.MoonPairs
open Catalog

/- SOURCE: Jerusalem Rosh Hashanah 1:6:1–3.
MODELING: Yose reports two different selections. Treat these as selections
from a single cohort. Keep Shimon’s general view about relatives
separate from the reasons attributed to the two institutions. -/

inductive Candidate where | father | son | freed deriving DecidableEq
inductive Forum where | priests | court deriving DecidableEq

def selected (reporter subject : Person) (f : Forum) (c : Candidate) :=
  reporter = «rabbi-yose-b-chalafta» ∧ subject = «toviyya-the-physician» ∧
  match f with
  | .priests => c ≠ .freed
  | .court => c ≠ .son

theorem common (c : Candidate) :
    (∀ f, selected «rabbi-yose-b-chalafta» «toviyya-the-physician» f c) ↔ c = .father := by
  constructor
  · intro h
    have p := (h .priests).2
    have q := (h .court).2
    cases c <;> simp_all
  · rintro rfl f
    cases f <;> simp [selected]

theorem coverage (c : Candidate) :
    ∃ f, selected «rabbi-yose-b-chalafta» «toviyya-the-physician» f c := by
  cases c
  · exact ⟨.court,by simp [selected]⟩
  · exact ⟨.priests,by simp [selected]⟩
  · exact ⟨.court,by simp [selected]⟩

theorem distinctPair (x y : Candidate) (h : x ≠ y) :
    ¬ ∀ f, selected «rabbi-yose-b-chalafta» «toviyya-the-physician» f x ∧
      selected «rabbi-yose-b-chalafta» «toviyya-the-physician» f y := by
  intro k
  exact h (((common x).mp fun f => (k f).1).trans ((common y).mp fun f => (k f).2).symm)

def possible (view : Person) (father son outsider : Prop) :=
  ((father ∨ son) ∧ outsider) ∨ (view = «shimon-bar-yochai» ∧ father ∧ son)

theorem additionalCase (f s x : Prop) :
    (possible «shimon-bar-yochai» f s x ∧ ¬ ((f ∨ s) ∧ x)) ↔ f ∧ s ∧ ¬ x := by
  unfold possible
  grind

end Talmud.MoonPairs
