import VerifiedTalmud.Catalog

namespace Talmud.Teachers
open Catalog

/- SOURCE: Jerusalem Horayot 3:4:7–9. Model the stated attribution
of first instruction, majority and illumination. A further tradition
switches names without saying which, so keep the reported practice
independent of the attribution. Instruction is measured in equal
units. These tests concern recognition as a teacher only. -/
structure Study where
  taught : Nat
  total : Nat
  opened : Bool
  clarified : Bool

def qualifies (authority : Person) (s : Study) :=
  (authority = «rabbi-meir» ∧ s.opened = true) ∨
  (authority = «rabbi-yehudah-b-ilai» ∧ s.total < 2 * s.taught) ∨
  (authority = «rabbi-yose-b-chalafta» ∧ s.clarified = true)

def practice (reporter authority : Person) (s : Study) :=
  reporter = «rabbi-abahu» ∧ authority = «rabbi-yochanan-b-napacha» ∧
  s.total < 2 * s.taught

theorem stated_reading (s : Study) :
    practice «rabbi-abahu» «rabbi-yochanan-b-napacha» s ↔
    qualifies «rabbi-yehudah-b-ilai» s := by
  simp [practice,qualifies,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide,
    show «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» by decide]

theorem at_most_one (s t : Study) (same : s.total = t.total)
    (disjoint : s.taught + t.taught ≤ s.total)
    (h : practice «rabbi-abahu» «rabbi-yochanan-b-napacha» s) :
    ¬ practice «rabbi-abahu» «rabbi-yochanan-b-napacha» t := by
  simp [practice] at *
  omega

def equalDivision (interpreter : Person) (s t : Study) :=
  interpreter = «rebbi-yose-b-rebbu-abun» ∧
  s.total = t.total ∧ s.taught = t.taught ∧ s.total = s.taught + t.taught

theorem equal_halves (s t : Study) (h : equalDivision «rebbi-yose-b-rebbu-abun» s t) :
    ¬ practice «rabbi-abahu» «rabbi-yochanan-b-napacha» s ∧
    ¬ practice «rabbi-abahu» «rabbi-yochanan-b-napacha» t := by
  simp [practice,equalDivision] at *
  omega

theorem one_unit (n : Nat) :
    ¬ practice «rabbi-abahu» «rabbi-yochanan-b-napacha» ⟨n,2*n,true,true⟩ ∧
    practice «rabbi-abahu» «rabbi-yochanan-b-napacha» ⟨n+1,2*n+1,false,false⟩ := by
  simp [practice]
  omega

/-- A single possible distribution of a student's instruction
separates all three criteria, with one teacher satisfying each. -/
theorem three_teachers :
    ∃ f : Person → Study,
      (f «rabbi-meir»).taught + (f «rabbi-yehudah-b-ilai»).taught +
        (f «rabbi-yose-b-chalafta»).taught = 5 ∧
      ∀ p q, (p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-yose-b-chalafta») →
        (q = «rabbi-meir» ∨ q = «rabbi-yehudah-b-ilai» ∨ q = «rabbi-yose-b-chalafta») →
        (f q).total = 5 ∧ (qualifies p (f q) ↔ p = q) := by
  refine ⟨fun p => if p = «rabbi-meir» then ⟨1,5,true,false⟩ else
    if p = «rabbi-yehudah-b-ilai» then ⟨3,5,false,false⟩ else ⟨1,5,false,true⟩,?_⟩
  constructor
  · decide
  · rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) <;> unfold qualifies <;> decide

/- 3:5:9. Keep the concluding, anonymous before/after advice
separate from both named priorities. Quantifying "most" by a
strict majority is a model, not a claim about textual history. -/
inductive Subject where | mishnah | talmud
  deriving DecidableEq
open Subject
def priority (speaker : Person) (x : Subject) :=
  (speaker = «rabbi-shmuel-b-nahmani» ∧ x = mishnah) ∨
  (speaker = «rabbi-yochanan-b-napacha» ∧ x = talmud)

def advice (compiler : Person) (included total : Nat) (x : Subject) :=
  compiler = rabi ∧ x = if total < 2 * included then talmud else mishnah

theorem advice_matches (included total : Nat) (s : Subject) (h : advice rabi included total s) :
    (priority «rabbi-shmuel-b-nahmani» s ↔ 2 * included ≤ total) ∧
    (priority «rabbi-yochanan-b-napacha» s ↔ total < 2 * included) := by
  rw [h.2]
  have ne : «rabbi-shmuel-b-nahmani» ≠ «rabbi-yochanan-b-napacha» := by decide
  split <;> simp [priority,ne,Ne.symm ne] <;> omega

theorem crossover (n total : Nat) :
    (advice rabi n total mishnah ∧ advice rabi (n+1) total talmud) ↔ n = total / 2 := by
  simp [advice]
  omega

/- 3:5:10. In Samuel's parable, model exact payment in small
units, no exchange and no change for a gold bar. Price is a
positive amount less than one bar. -/
def pays (speaker : Person) (bar bars coins due : Nat) :=
  speaker = «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» ∧
    ∃ b c, b ≤ bars ∧ c ≤ coins ∧ b * bar + c = due

theorem small_payments (bar bars coins due : Nat) (h : due < bar) :
    pays «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» bar bars coins due ↔ due ≤ coins := by
  constructor
  · rintro ⟨_,b,c,_,k,e⟩
    by_cases z : b = 0
    · simp [z] at e
      omega
    · have l : 1 * bar ≤ b * bar := Nat.mul_le_mul_right bar (by omega)
      omega
  · exact fun k => ⟨rfl,0,due,Nat.zero_le _,k,by simp⟩

theorem equal_wealth (bar due : Nat) (positive : 0 < due) (small : due < bar) :
    pays «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» bar 0 bar due ∧
    ¬ pays «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» bar 1 0 due := by
  rw [small_payments _ _ _ _ small,small_payments _ _ _ _ small]
  omega

end Talmud.Teachers
