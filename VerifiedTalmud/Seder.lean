import VerifiedTalmud.Catalog

/-!
# The Passover narrative and the end of the first portion of Hallel

SOURCE: Mishnah Pesachim 10:5–6. We isolate the three explanations, where
to pause Hallel, and the form of the redemption blessing. We omit the
rest of the Seder, including the instruction about personal identification
with the Exodus. The tests below do not establish ritual sufficiency.
-/

namespace Talmud.Seder

/-- MODELING: an entry records an explanation already given. Someone must
first assess its meaning. The list may include repeated explanations. -/
inductive Topic
  | pesach  -- the houses spared in Egypt
  | matzah  -- redemption from Egypt
  | maror   -- the bitterness of servitude
  deriving DecidableEq, Repr

structure Requirement where
  speaker : Person
  topics : List Topic

/-- SOURCE: Mishnah Pesachim 10:5. -/
def three : Requirement :=
  ⟨Catalog.«rabban-gamliel», [.pesach, .matzah, .maror]⟩

def covers (r : Requirement) (xs : List Topic) : Prop := r.topics ⊆ xs

/-- Only a necessary condition. A separate judgment supplies fulfillment. -/
def necessary (r : Requirement) (xs : List Topic) (fulfilled : Prop) : Prop :=
  fulfilled → covers r xs

theorem minimum_length (xs : List Topic)
    (fulfilled : Prop) (rule : necessary three xs fulfilled) (done : fulfilled) :
    three.speaker = Person.gamliel ∧ 3 ≤ xs.length := by
  have distinct : three.topics.Nodup := by decide
  exact ⟨rfl, distinct.length_le_of_subset (rule done)⟩

/-- Each topic can be the sole omission. The other two together cannot
supply its place, even when both have been explained. -/
theorem independent_omission (t : Topic) :
    ∃ xs : List Topic, (∀ u : Topic, u ∈ xs ↔ u ≠ t) ∧ ¬ covers three xs := by
  refine ⟨three.topics.filter (· != t), ?_, ?_⟩
  · intro u
    cases t <;> cases u <;> decide
  · intro h
    have missing := h (show t ∈ three.topics by cases t <;> decide)
    simp at missing

/-- A final explanation completes the list exactly when every requirement
still missing from the prefix concerns that topic. -/
theorem final_explanation (xs : List Topic) (t : Topic) :
    covers three (xs ++ [t]) ↔ ∀ u ∈ three.topics, u ∉ xs → u = t := by
  constructor
  · intro ok u hu absent
    simpa [absent] using (show u ∈ xs ++ [t] from ok hu)
  · intro h u hu
    by_cases present : u ∈ xs
    · exact List.mem_append_left _ present
    · exact List.mem_append_right _ (List.mem_singleton.mpr (h u hu present))

/-- Repeating one subject arbitrarily many times cannot cover all three. -/
theorem repetition_fails (n : Nat) (t : Topic) : ¬ covers three (List.replicate n t) := by
  intro h
  have a := h (show Topic.pesach ∈ three.topics by decide)
  have b := h (show Topic.matzah ∈ three.topics by decide)
  simp only [List.mem_replicate] at a b
  exact Topic.noConfusion (a.2.trans b.2.symm)

/-- DISPUTE: Mishnah Pesachim 10:6. The schools are collectives. -/
inductive School
  | beitShammai | beitHillel
  deriving DecidableEq, Repr

/-- Last complete psalm before the meal. -/
def endpoint : School → Nat
  | .beitShammai => 113
  | .beitHillel => 114

/-- DISPUTE: Rabbi Tarfon ends without a separate concluding formula.
Rabbi Akiva adds a petition for future festivals and a formal conclusion. -/
inductive Ending
  | brief | extended
  deriving DecidableEq, Repr

def author : Ending → Person
  | .brief => Catalog.«rabbi-tarfon»
  | .extended => Catalog.«rabbi-akiva»

/-- MODELING: the two questions are independent coordinates. This does
not assign either rabbi to a school or attest a historical combination. -/
structure Reading where
  lastPsalm : Nat
  formalClose : Bool
  deriving DecidableEq, Repr

def reading (s : School) (e : Ending) : Reading :=
  ⟨endpoint s, e == .extended⟩

theorem named_endings (s : School) (a b : Ending)
    (ha : author a = Person.tarfon) (hb : author b = Person.akiva) :
    (reading s a).lastPsalm = (reading s b).lastPsalm ∧
    (reading s a).formalClose = false ∧ (reading s b).formalClose = true := by
  cases a <;> cases b <;> first | contradiction | exact ⟨rfl, rfl, rfl⟩

theorem endpoint_independent (e : Ending) :
    (reading .beitShammai e).lastPsalm < (reading .beitHillel e).lastPsalm ∧
    (reading .beitShammai e).formalClose = (reading .beitHillel e).formalClose :=
  ⟨Nat.lt_succ_self 113, rfl⟩

/-- The pair of observations distinguishes every combination in the model. -/
theorem reading_identifies_choices (s t : School) (a b : Ending) :
    reading s a = reading t b ↔ s = t ∧ author a = author b := by
  cases s <;> cases t <;> cases a <;> cases b <;> decide

end Talmud.Seder
