import VerifiedTalmud.Catalog

namespace Talmud.FestivalCarrying
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Beitzah 1:7:1–4.
The child, the chair and the key are separate inquiries. A sufficient
reason below establishes only the stated permission in its own case. -/

/-- The positive permissions of the lenient school. Its silence about
adults is compared with the restrictive inference proposed in the question. -/
inductive Reading where
  | childOnly
  | includesAdult (p : Person)
  | frailty

def covered (r : Reading) (adult frail : Bool) : Prop :=
  match r with
  | .childOnly => adult = false
  | .includesAdult p => p = «rebbi-samuel-b-rebbi-yose-b-rebbi-abun»
  | .frailty => adult = false ∨ frail = true

theorem examples_underdetermine :
    (∀ f, covered .childOnly false f ↔
      covered (.includesAdult «rebbi-samuel-b-rebbi-yose-b-rebbi-abun») false f) ∧
    (∀ f, ¬ (covered .childOnly true f ↔
      covered (.includesAdult «rebbi-samuel-b-rebbi-yose-b-rebbi-abun») true f)) := by
  simp [covered]

/-- Do not confuse the amora who was carried with the sage who comments. -/
def bedReport (subject : Person) (adult frail : Bool) : Prop :=
  subject = «shmuel-(amora)» ∧ adult ∧ frail = false

theorem health_reply (a f : Bool) (h : bedReport «shmuel-(amora)» a f) :
    covered (.includesAdult «rebbi-samuel-b-rebbi-yose-b-rebbi-abun») a f ∧
    ¬ covered .frailty a f ∧ ¬ covered .childOnly a f := by
  obtain ⟨_,rfl,rfl⟩ := h
  simp [covered]

/-- DISPUTE: an actual public task versus a possible future need.
Scenario zero represents established present need. Positive indices
represent possible later needs. Their number is a modeling parameter. -/
def possible (p : Person) (need : Nat → Prop) (untilTime : Nat) : Prop :=
  p = «rabbi-yehoshua-b-levi» ∧ ∃ t, t ≤ untilTime ∧ need t

theorem current_included (need : Nat → Prop) (horizon : Nat) (h : need 0) :
    possible «rabbi-yehoshua-b-levi» need horizon := by
  exact ⟨rfl,0,Nat.zero_le _,h⟩

theorem extra_public_cases (need : Nat → Prop) (horizon : Nat) :
    (possible «rabbi-yehoshua-b-levi» need horizon ∧ ¬ need 0) ↔
    (¬ need 0 ∧ ∃ t, 0 < t ∧ t ≤ horizon ∧ need t) := by
  constructor
  · rintro ⟨⟨_,t,ht,hn⟩,absent⟩
    refine ⟨absent,t,?_,ht,hn⟩
    by_cases h : t = 0
    · exact False.elim (absent (h ▸ hn))
    omega
  · rintro ⟨absent,t,_,ht,hn⟩
    exact ⟨⟨rfl,t,ht,hn⟩,absent⟩

/-- The permission to bring bread is expressed in terms of possible
need. A prospective judgment places no condition on which scenario
actually materializes. -/
def bread (p : Person) (need : Nat → Prop) (horizon : Nat) : Prop :=
  p = «rebbi-mattaniah» ∧ possible «rabbi-yehoshua-b-levi» need horizon

theorem possibility_not_certainty (horizon : Nat) :
    (∃ need, bread «rebbi-mattaniah» need horizon ∧
      ∃ t, t ≤ horizon ∧ ¬ need t) ↔ 0 < horizon := by
  constructor
  · rintro ⟨need,⟨_,_,i,hi,yes⟩,j,hj,no⟩
    have ne : i ≠ j := by
      intro h
      exact no (h ▸ yes)
    omega
  · intro h
    exact ⟨fun t => t = 1,⟨rfl,rfl,1,h,rfl⟩,0,Nat.zero_le _,by decide⟩

/-- SOURCE: a key to food versus a key to implements.
The jewel box's label is kept independent of its contents. -/
structure Box where
  pepper : Nat
  otherFood : Nat
  implements : Nat
  jewelBox : Bool

def fits (p : Person) (b : Box) : Prop :=
  p = «rav-hoshaia-b-rav-isaac» ∧ 0 < b.pepper + b.otherFood

def holding (p : Person) (b : Box) : Prop :=
  p = «rabbi-abahu» ∧ b.jewelBox ∧ 0 < b.pepper

theorem answer_to_objection (b : Box) (h : holding «rabbi-abahu» b) :
    fits «rav-hoshaia-b-rav-isaac» b ∧ b.jewelBox = true := by
  obtain ⟨_,label,pepper⟩ := h
  exact ⟨⟨rfl,by omega⟩,label⟩

theorem same_label_opposite_answers (tools : Nat) :
    ∃ a b, holding «rabbi-abahu» a ∧ a.jewelBox = b.jewelBox ∧
      a.implements = tools ∧ b.implements = tools ∧
      fits «rav-hoshaia-b-rav-isaac» a ∧ ¬ fits «rav-hoshaia-b-rav-isaac» b := by
  refine ⟨⟨1,0,tools,true⟩,⟨0,0,tools,true⟩,?_,rfl,rfl,rfl,?_,?_⟩ <;>
    simp [holding,fits]

theorem when_pepper_decisive (b : Box) :
    (fits «rav-hoshaia-b-rav-isaac» b ∧
     ¬ fits «rav-hoshaia-b-rav-isaac» {b with pepper := 0}) ↔
    0 < b.pepper ∧ b.otherFood = 0 := by
  simp [fits]
  omega

theorem coexistence_unsettled :
    (∃ b, holding «rabbi-abahu» b ∧ b.implements = 0) ∧
    (∃ b, holding «rabbi-abahu» b ∧ 0 < b.implements) := by
  exact ⟨⟨⟨1,0,0,true⟩,⟨rfl,rfl,by decide⟩,rfl⟩,
    ⟨⟨1,0,1,true⟩,⟨rfl,rfl,by decide⟩,by decide⟩⟩

end Talmud.FestivalCarrying
