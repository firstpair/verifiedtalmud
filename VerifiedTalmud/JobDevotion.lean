import VerifiedTalmud.Catalog

namespace Talmud.JobDevotion
open Catalog

/- SOURCE: Jerusalem Sotah 5:5:1–4. Rabbi Yehoshua b. Hyrcanus
leaves the first quotation equivocal and appeals to the next
verse. A second argument in Rabbi Yehuda's name reasons from
swearing by the king's life. The later typology places Job under
fear and Abraham under love. Treat the voices separately.

MODELING: test the supplied interpretive implications, without
deciding a reading of לו / לא or claiming historical knowledge
of anyone's motives. Love and fear are independent predicates
unless exclusivity is explicitly required. -/
structure Motives where
  loves : Person → Prop
  fears : Person → Prop

inductive Support where | integrity | oath
  deriving DecidableEq
open Support

def argument (voice subject : Person) (s : Support) (evidence : Prop) (m : Motives) :=
  subject = «job-of-uz» ∧
  ((voice = «rabbi-yehoshua-b-hyrcanus» ∧ s = integrity) ∨
   (voice = «rabbi-yehudah-b-ilai» ∧ s = oath)) ∧
  (evidence → m.loves subject)

theorem support_test (a b : Prop) :
    (∀ m, argument «rabbi-yehoshua-b-hyrcanus» «job-of-uz» integrity a m →
      argument «rabbi-yehudah-b-ilai» «job-of-uz» oath b m → m.loves «job-of-uz») ↔
      a ∨ b := by
  constructor
  · intro h
    exact h ⟨fun _ => a ∨ b,fun _ => False⟩ ⟨rfl,Or.inl ⟨rfl,rfl⟩,Or.inl⟩
      ⟨rfl,Or.inr ⟨rfl,rfl⟩,Or.inr⟩
  · rintro hab m x y
    exact hab.elim x.2.2 y.2.2

theorem positive_not_exclusive :
    ∃ m, argument «rabbi-yehoshua-b-hyrcanus» «job-of-uz» integrity True m ∧
      argument «rabbi-yehudah-b-ilai» «job-of-uz» oath True m ∧
      m.loves «job-of-uz» ∧ m.fears «job-of-uz» := by
  exact ⟨⟨fun _ => True,fun _ => True⟩,⟨rfl,Or.inl ⟨rfl,rfl⟩,id⟩,
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,id⟩,trivial,trivial⟩

def typology (fearExample loveExample : Person) (m : Motives) :=
  fearExample = «job-of-uz» ∧ loveExample = «abraham» ∧
    m.fears fearExample ∧ m.loves loveExample

def exclusive (voice subject : Person) (m : Motives) :=
  voice = «rabbi-yehoshua-b-hyrcanus» ∧ subject = «job-of-uz» ∧
  m.loves subject ∧ ¬ m.fears subject

theorem literal_tension (m : Motives)
    (h : exclusive «rabbi-yehoshua-b-hyrcanus» «job-of-uz» m) :
    ¬ typology «job-of-uz» «abraham» m := by
  exact fun t => h.2.2.2 t.2.2.1

theorem separate_voices :
    ∃ x y, exclusive «rabbi-yehoshua-b-hyrcanus» «job-of-uz» x ∧
      typology «job-of-uz» «abraham» y ∧
      x.loves = y.loves ∧ (∀ p, p ≠ «job-of-uz» → (x.fears p ↔ y.fears p)) := by
  exact ⟨⟨fun _ => True,fun _ => False⟩,⟨fun _ => True,fun p => p = «job-of-uz»⟩,
    ⟨rfl,rfl,trivial,id⟩,⟨rfl,rfl,rfl,trivial⟩,rfl,fun _ h => by simp [h]⟩

/- :3. "A lover does not hate" and "one who fears does not
rebel" are tested only in the directions stated. -/
def restraints (m : Motives) (hates rebels : Person → Prop) :=
  ∀ p, (m.loves p → ¬ hates p) ∧ (m.fears p → ¬ rebels p)

theorem joint_consequence (m : Motives) (hates rebels : Person → Prop)
    (h : restraints m hates rebels) (t : typology «job-of-uz» «abraham» m) :
    ¬ rebels «job-of-uz» ∧ ¬ hates «abraham» := by
  exact ⟨(h _).2 t.2.2.1,(h _).1 t.2.2.2⟩

theorem crossed_conclusions_open :
    ∃ m hates rebels, restraints m hates rebels ∧ typology «job-of-uz» «abraham» m ∧
      hates «job-of-uz» ∧ rebels «abraham» := by
  refine ⟨⟨fun p => p = «abraham»,fun p => p = «job-of-uz»⟩,
    fun p => p = «job-of-uz»,fun p => p = «abraham»,?_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro p
  have ne : «abraham» ≠ «job-of-uz» := by decide
  exact ⟨fun a b => ne (a.symm.trans b),fun a b => ne (b.symm.trans a)⟩

end Talmud.JobDevotion
