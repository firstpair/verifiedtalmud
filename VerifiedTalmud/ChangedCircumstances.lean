import VerifiedTalmud.Catalog

namespace Talmud.ChangedCircumstances
open Catalog

/- SOURCE: Jerusalem Nazir 5:3:1–3. Nahum from Media releases
the group answering no to his counterfactual. The Sages separate
the two temporal orders. The animal analogy concerns the one
specified at home, not just a loss of means.

MODELING: assume the group's answer, and exclude simultaneous
events. "Released" here records the modeled absence of an
obligation, without equating the legal mechanisms. -/
def released (voice : Option Person) (vow event : Nat) :=
  voice = some «nahum-hamedi» ∨ (voice = none ∧ event < vow)

theorem disputed_vows (v e : Nat) (distinct : v ≠ e) :
    (released (some «nahum-hamedi») v e ∧ ¬ released none v e) ↔ v < e := by
  simp [released]
  omega

theorem split_group (a b event : Nat) (before : a < event) (later : event < b) :
    released (some «nahum-hamedi») a event ∧ released (some «nahum-hamedi») b event ∧
    ¬ released none a event ∧ released none b event := by
  simp [released]
  omega

/- :2. Students of Hiyya bar Julianus report a question. Model
a vow after theft and before return, looking back after return.
Only the two proposed starting times are considered. -/
def question (studentsOf : Person) (lost vow back onset : Nat) :=
  studentsOf = «rebbi-hiyya-b-julianus» ∧ lost < vow ∧ vow < back ∧
  (onset = vow ∨ onset = back)

theorem common_period (l v b t : Nat) (hl : l < v) (hb : v < b) :
    (∀ n, question «rebbi-hiyya-b-julianus» l v b n → n ≤ t) ↔ b ≤ t := by
  constructor
  · exact fun h => h b ⟨rfl,hl,hb,Or.inr rfl⟩
  · intro h n a
    rcases a.2.2.2 with rfl | rfl <;> omega

theorem disputed_period (l v b t : Nat) (hl : l < v) (hb : v < b) :
    (∃ x y, question «rebbi-hiyya-b-julianus» l v b x ∧
      question «rebbi-hiyya-b-julianus» l v b y ∧ x ≤ t ∧ t < y) ↔
      v ≤ t ∧ t < b := by
  constructor
  · rintro ⟨x,y,h,k,a,c⟩
    have := h.2.2.2
    have := k.2.2.2
    omega
  · exact fun h => ⟨v,b,⟨rfl,hl,hb,Or.inl rfl⟩,⟨rfl,hl,hb,Or.inr rfl⟩,h⟩

/- :3. Knowing the prediction is compatible with expecting
its fulfillment later. Use an abstract earliest expected date,
without presupposing any date specified in the prophecy. -/
def objection (p : Person) (knew : Prop) (v e earliest : Nat) :=
  p = «rabbi-ila-jerusalem» ∧ knew ∧ v < e ∧ e < earliest

theorem surprise_possible (v e : Nat) :
    (∃ expected, objection «rabbi-ila-jerusalem» True v e expected) ↔
    released (some «nahum-hamedi») v e ∧ ¬ released none v e ∧ v ≠ e := by
  constructor
  · rintro ⟨_,h⟩
    have := h.2.2.1
    simp [released]
    omega
  · intro h
    simp [released] at h
    exact ⟨e+1,rfl,trivial,by omega,Nat.lt_succ_self _⟩

theorem prediction_insufficient (e : Nat) (positive : 0 < e) :
    ¬ (∀ v t, objection «rabbi-ila-jerusalem» True v e t → released none v e) := by
  intro h
  have a := h 0 (e+1) ⟨rfl,trivial,positive,Nat.lt_succ_self _⟩
  simp [released] at a

end Talmud.ChangedCircumstances
