import VerifiedTalmud.Catalog

namespace Talmud.SkiffLessons
open Catalog

/- SOURCE: Jerusalem Shabbat 4:2:9.
MODELING: Only the unqualified Hebrew name יונתן is recorded by
rabbi-yonatan. The English witness has Johanan. Model an answer that
first becomes available after a finite run of unanswered questions.
The text supplies neither the number nor a timetable. The skiff test
captures the explanation offered by Hanina, not all impurity law. -/

def history (reporter teacher respondent : Person) (answer : Nat → Prop) (first : Nat) :=
  reporter = «rabbi-yaakov-b-idi» ∧ teacher = «rabbi-yonatan» ∧
    respondent = «rabbi-hanina-b-antigonos» ∧
    (∀ i, i < first → ¬ answer i) ∧ answer first

theorem noCutoff (through : Nat) :
    ∃ first answer, through < first ∧
      history «rabbi-yaakov-b-idi» «rabbi-yonatan» «rabbi-hanina-b-antigonos» answer first := by
  exact ⟨through+1,fun i => i = through+1,by omega,rfl,rfl,rfl,fun i h => by omega,rfl⟩

theorem firstUnique (answer : Nat → Prop) (i j : Nat)
    (a : history «rabbi-yaakov-b-idi» «rabbi-yonatan» «rabbi-hanina-b-antigonos» answer i)
    (b : history «rabbi-yaakov-b-idi» «rabbi-yonatan» «rabbi-hanina-b-antigonos» answer j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (b.2.2.2.1 i h a.2.2.2.2).elim
  · exact h
  · exact (a.2.2.2.1 j h b.2.2.2.2).elim

theorem samePast (through : Nat) :
    ∃ a b : Nat → Prop, (∀ i, i ≤ through → (a i ↔ b i)) ∧
      history «rabbi-yaakov-b-idi» «rabbi-yonatan» «rabbi-hanina-b-antigonos» a (through+1) ∧
      history «rabbi-yaakov-b-idi» «rabbi-yonatan» «rabbi-hanina-b-antigonos» b (through+2) ∧
      ¬ b (through+1) := by
  refine ⟨fun i => i = through+1,fun i => i = through+2,?_,
    ⟨rfl,rfl,rfl,?_,rfl⟩,⟨rfl,rfl,rfl,?_,rfl⟩,?_⟩ <;> intros <;> omega

theorem guaranteedHearing (attend : Nat → Prop) (minimum : Nat) :
    (∀ a first, minimum ≤ first →
      history «rabbi-yaakov-b-idi» «rabbi-yonatan» «rabbi-hanina-b-antigonos» a first →
        ∃ i, attend i ∧ a i) ↔ ∀ i, minimum ≤ i → attend i := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,e⟩ := h (fun j => j = i) i hi
      ⟨rfl,rfl,rfl,fun j hj => Nat.ne_of_lt hj,rfl⟩
    exact e ▸ hj
  · exact fun h _ i hi k => ⟨i,h i hi,k.2.2.2.2⟩

inductive Position where | water | land | astride deriving DecidableEq

def carried (teacher : Person) (full : Prop) (start finish : Position) :=
  teacher = «rabbi-hanina-b-antigonos» ∧ full ∧
    ((start = .water ∧ finish = .land) ∨ (start = .land ∧ finish = .water))

theorem directions (loaded : Prop) (a b : Position) :
    carried «rabbi-hanina-b-antigonos» loaded a b ↔
      loaded ∧ a ≠ b ∧ a ≠ .astride ∧ b ≠ .astride := by
  cases a <;> cases b <;> simp [carried]

theorem cargoAlone :
    ¬ ∃ f : Prop → Prop, ∀ full a b,
      (f full ↔ carried «rabbi-hanina-b-antigonos» full a b) := by
  rintro ⟨_,h⟩
  have good := (h True .water .land).mpr ⟨rfl,trivial,.inl ⟨rfl,rfl⟩⟩
  have bad := (h True .astride .astride).mp good
  simp [carried] at bad

inductive Use where | bedding | tent

def prepared (source : Person) (u : Use) (ties : Use → Prop) :=
  source = «rabbi-hanina-b-antigonos» ∧ ties u

theorem bothUses (ties : Use → Prop) :
    (∀ u, prepared «rabbi-hanina-b-antigonos» u ties) ↔
      ties .bedding ∧ ties .tent := by
  constructor
  · exact fun h => ⟨(h .bedding).2,(h .tent).2⟩
  · intro h u
    cases u
    · exact ⟨rfl,h.1⟩
    · exact ⟨rfl,h.2⟩

end Talmud.SkiffLessons
