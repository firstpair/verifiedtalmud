import VerifiedTalmud.Catalog

/-! Jerusalem Sotah 9:13:3–4, Sotah 33a:8 and 48b:7–9.
The assemblies' identifications are kept separate from the unnamed
declarations. "Pupil" records the words of a eulogy only. -/
namespace Talmud.HeavenlyVoice
open Catalog

inductive News where
  | antioch | decrees
  deriving DecidableEq

def west : List (Person × News) :=
  [(«shimon-hatzaddik»,.decrees), («yochanan-the-high-priest»,.antioch)]
def east : List (Person × News) :=
  [(«yochanan-the-high-priest»,.antioch), («shimon-hatzaddik»,.decrees)]

theorem reverse_reports : west ≠ east ∧ west.reverse = east := by decide

theorem attribution (news : News) (p : Person) :
    ((p,news) ∈ west ∨ (p,news) ∈ east) ↔
    (p = «shimon-hatzaddik» ∧ news = .decrees) ∨
    (p = «yochanan-the-high-priest» ∧ news = .antioch) := by
  rw [← reverse_reports.2, List.mem_reverse]
  simp [west]

inductive Place where
  | jericho | yavne
  deriving DecidableEq

def recognized : Place → Person
  | .jericho => hillel
  | .yavne => «shmuel-the-little»

def eulogy (p teacher : Person) :=
  (p = hillel ∧ teacher = ezra) ∨
  (p = «shmuel-the-little» ∧ teacher = hillel)

theorem assemblies (p : Person) :
    (∃ town, recognized town = p) ↔ ∃ teacher, eulogy p teacher := by
  constructor
  · rintro ⟨town,rfl⟩
    cases town
    · exact ⟨ezra,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨hillel,.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨_,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact ⟨.jericho,rfl⟩
    · exact ⟨.yavne,rfl⟩

theorem link (p : Person) :
    (eulogy «shmuel-the-little» p ∧ eulogy p ezra) ↔ p = hillel := by
  have a : «shmuel-the-little» ≠ hillel := by decide
  have b : ezra ≠ hillel := by decide
  simp [eulogy,a,b]

theorem chain (p q : Person) :
    (∃ mid, eulogy p mid ∧ eulogy mid q) ↔ p = «shmuel-the-little» ∧ q = ezra := by
  constructor
  · rintro ⟨mid,a,b⟩
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with ⟨e,rfl⟩|⟨e,rfl⟩
    · exact False.elim ((by decide : ezra ≠ hillel) e)
    · exact False.elim ((by decide : ezra ≠ «shmuel-the-little») e)
    · exact ⟨rfl,rfl⟩
    · exact False.elim ((by decide : hillel ≠ «shmuel-the-little») e)
  · rintro ⟨rfl,rfl⟩
    exact ⟨hillel,(link _).mpr rfl⟩

theorem not_transitive :
    ¬∀ p q r, eulogy p q → eulogy q r → eulogy p r := by
  intro step
  have h := (link _).mpr rfl
  have direct := step _ _ _ h.1 h.2
  exact (by unfold eulogy; decide : ¬eulogy «shmuel-the-little» ezra) direct

def intended (p : Person) := (∃ t, eulogy p t) ∨ p = «rabbi-yehudah-b-bava»

theorem unspoken (p : Person) :
    (intended p ∧ ¬∃ town, recognized town = p) ↔ p = «rabbi-yehudah-b-bava» := by
  rw [assemblies]
  constructor
  · exact fun h => h.1.resolve_left h.2
  · rintro rfl
    refine ⟨.inr rfl, ?_⟩
    rintro ⟨_,⟨h,_⟩|⟨h,_⟩⟩
    · exact (by decide : «rabbi-yehudah-b-bava» ≠ hillel) h
    · exact (by decide : «rabbi-yehudah-b-bava» ≠ «shmuel-the-little») h

def declaration (fit : Place → Person → Prop) :=
  ∀ t, ∃ p, fit t p ∧ ∀ q, fit t q → q = p

/-- No attendance lists or other identifying evidence are supplied
to this test of what the two bare announcements entail. -/
theorem anonymity (other : Place → Person)
    (j : hillel ≠ other .jericho) (y : «shmuel-the-little» ≠ other .yavne) :
    ∃ fit, declaration fit ∧ ¬fit .jericho hillel ∧ ¬fit .yavne «shmuel-the-little» := by
  exact ⟨fun t p => p = other t, fun _ => ⟨_,rfl,fun _ e => e⟩,j,y⟩

theorem recognition_unique (fit : Place → Person → Prop) (announced : declaration fit)
    (accurate : ∀ t, fit t (recognized t)) (t : Place) (p : Person) :
    fit t p ↔ p = recognized t := by
  obtain ⟨_,_,one⟩ := announced t
  exact ⟨fun h => (one _ h).trans (one _ (accurate t)).symm,fun e => e.symm ▸ accurate t⟩

end Talmud.HeavenlyVoice
