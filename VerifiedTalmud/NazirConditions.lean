import VerifiedTalmud.Catalog

/-!
# Uncertain obligations and words of confirmation

SOURCE: Jerusalem Talmud Nazir 2:8:1. In the case of an uncertain first
birth followed by a qualifying birth Rabbi Shimon assigns one period
to the original obligation and the other to a voluntary undertaking.
The unqualified tanna is conventionally indexed as Shimon bar Yohai.

MODELING: The condition is an opaque proposition. There is no judgment
about the underlying event. Only the status of the two periods is modeled.

DISPUTE: Nazir 2:8:2, Jerusalem. Rabbi Yose son of Rabbi Bun reports
a disagreement over one or two periods. Rabbi Mana presents Shmuel's
position as a question. Keep this alternative report separate. The
Venice text gives forty or fifty days, Guggenheimer's English thirty or
fifty. Neither number is used to decide whether duration is an end doubt.

SOURCE: Jerusalem Talmud Nazir 4:1:6. Rabbi Hiyya and Rabbi Hoshaia
differ over words of approval. Follow Guggenheimer in taking "amen"
and explicit confirmation as alternative formulas.

MODELING: The last section tests only loss of the power to dissolve
through confirmation. Assume other prerequisites. A sequence is a list
of unwithdrawn responses, where any confirming one suffices. Omit the
separate question of joining in the vow by saying "and I".
-/

namespace Talmud.NazirConditions
open Catalog

def assignment (teacher : Person) (condition first second : Prop) : Prop :=
  teacher = «shimon-bar-yochai» ∧ (first ↔ condition) ∧ (second ↔ ¬ condition)

theorem one_obligation (c x y : Prop) (h : assignment «shimon-bar-yochai» c x y) :
    (x ∨ y) ∧ ¬ (x ∧ y) := by
  rw [h.2.1, h.2.2]
  simp [Classical.em]

theorem roles_reverse (c x y : Prop) :
    assignment «shimon-bar-yochai» c x y ↔ assignment «shimon-bar-yochai» (¬ c) y x := by
  simp [assignment, and_comm]

theorem no_fixed_roles :
    ¬ ∃ x y : Prop, ∀ c : Prop, assignment «shimon-bar-yochai» c x y := by
  rintro ⟨x,y,h⟩
  exact (h False).2.1.mp ((h True).2.1.mpr trivial)

inductive Doubt where
  | existence | duration | count
  deriving DecidableEq

/-- Only Rabbi Yose's report is encoded in this classification. -/
def beginning (reporter teacher : Person) (question : Doubt) : Prop :=
  reporter = «rebbi-yose-b-rebbu-abun» ∧
    ((teacher = «rabbi-chiyya-b-abba» ∧ question = .existence) ∨
     (teacher = «rabbi-shmuel-b-yitzhak» ∧ question ≠ .duration))

theorem classification_gap (q : Doubt) :
    (¬ (beginning «rebbi-yose-b-rebbu-abun» «rabbi-chiyya-b-abba» q ↔
        beginning «rebbi-yose-b-rebbu-abun» «rabbi-shmuel-b-yitzhak» q)) ↔
    q = .count := by
  cases q <;> simp [beginning, «rabbi-chiyya-b-abba», «rabbi-shmuel-b-yitzhak»]

/-- Both duration and multiplicity presuppose a vow. -/
def certainVow (q : Doubt) := decide (q ≠ .existence)

theorem no_existence_classifier :
    ¬ ∃ f : Bool → Prop, ∀ q,
      (f (certainVow q) ↔ beginning «rebbi-yose-b-rebbu-abun» «rabbi-shmuel-b-yitzhak» q) := by
  rintro ⟨f,h⟩
  have hc := h .count
  have hd := h .duration
  simp [certainVow, beginning] at hc hd
  exact hd hc

theorem existence_suffices (q : Doubt) :
    beginning «rebbi-yose-b-rebbu-abun» «rabbi-chiyya-b-abba» q ↔
      certainVow q = false := by
  cases q <;> simp [certainVow, beginning, «rabbi-chiyya-b-abba», «rabbi-shmuel-b-yitzhak»]

/-- Test whether an alternative reading of the disputed count could
change a classification. The parameter leaves that one case open. -/
def unresolved (asBeginning : Prop) (q : Doubt) :=
  q = .existence ∨ (q = .count ∧ asBeginning)

theorem robust_cases (q : Doubt) :
    (∀ choice : Prop, unresolved choice q ↔
      beginning «rebbi-yose-b-rebbu-abun» «rabbi-shmuel-b-yitzhak» q) ↔
    q ≠ .count := by
  cases q <;> simp [unresolved, beginning]
  exact ⟨False, id⟩

inductive Response where
  | approval | amen | confirmed | objection
  deriving DecidableEq

def binding (teacher : Person) (rs : List Response) : Prop :=
  .amen ∈ rs ∨ .confirmed ∈ rs ∨ (teacher = «rabbi-chiyya» ∧ .approval ∈ rs)

theorem response_gap (rs : List Response) :
    (binding «rabbi-chiyya» rs ∧ ¬ binding «rabbi-oshaya» rs) ↔
      .approval ∈ rs ∧ .amen ∉ rs ∧ .confirmed ∉ rs := by
  simp [binding, «rabbi-chiyya», «rabbi-oshaya»]
  grind

theorem common_confirmation (rs : List Response) :
    (binding «rabbi-chiyya» rs ∧ binding «rabbi-oshaya» rs) ↔
      .amen ∈ rs ∨ .confirmed ∈ rs := by
  simp [binding, «rabbi-chiyya», «rabbi-oshaya»]
  grind

theorem repeated_approval (n : Nat) :
    (binding «rabbi-chiyya» (List.replicate n .approval) ∧
      ¬ binding «rabbi-oshaya» (List.replicate n .approval)) ↔ 0 < n := by
  rw [response_gap]
  simp [List.mem_replicate]
  omega

end Talmud.NazirConditions
