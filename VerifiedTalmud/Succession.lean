import VerifiedTalmud.Catalog

/-!
# Samuel's appearance and the timing of David's reign

SOURCE: Taanit 5b:3–7. Rav Nachman contrasts the description of Samuel
as old with the report of fifty-two years. Rabbi Yitzhak quotes Rabbi
Yohanan's explanation. Samuel appeals to the precedents of Moses and
Aaron. Saul's reign should not end in Samuel's lifetime. David's allotted
time has come, and the reigns must not overlap. In the narrative, apparent
old age removes the worry about public suspicion.

MODELING: One ordered clock. It marks the end of Samuel's life, the
end of Saul's reign and the start of David's. Equal indices can represent
ordered events in one interval. A deadline for David's accession suffices,
without assigning its date. The threshold for an ordinarily elderly
appearance is a parameter, not a historical age standard. The public
concern is modeled only by whether Samuel appears old at his endpoint.
We distinguish the appearance from a change in elapsed time. The age-52
test counts years from Samuel's birth. The two and a half years at Gibeah
are not equated with the length of Samuel's life or of Saul's entire reign.
The model tests the argument and does not infer any individual's guilt.
-/

namespace Talmud.Succession
open Catalog

abbrev Clock := Person → Nat

def order (t : Clock) (prophet first next : Person) (due : Nat) : Prop :=
  t prophet ≤ t first ∧ t first ≤ t next ∧ t next ≤ due

def appearsOld (t : Clock) (p : Person) (ordinary : Nat) (early : Bool) : Prop :=
  ordinary ≤ t p ∨ early = true

def possible (p a b : Person) (age due ordinary : Nat) (early : Bool) : Prop :=
  ∃ t : Clock, t p = age ∧ order t p a b due ∧ appearsOld t p ordinary early

theorem deadline (t : Clock) (due : Nat)
    (h : order t «samuel-(prophet)» «king-saul» «king-david» due) :
    t «samuel-(prophet)» ≤ due := Nat.le_trans h.1 (Nat.le_trans h.2.1 h.2.2)

theorem feasible_iff (age due ordinary : Nat) (early : Bool) :
    possible «samuel-(prophet)» «king-saul» «king-david» age due ordinary early ↔
      age ≤ due ∧ (ordinary ≤ age ∨ early = true) := by
  constructor
  · rintro ⟨t,rfl,h,hp⟩
    exact ⟨deadline t due h,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨fun _ => age, rfl, ⟨Nat.le_refl _,Nat.le_refl _,h⟩,hp⟩

theorem age_fifty_two (ordinary due : Nat) (young : 52 < ordinary) (early : Bool) :
    possible «samuel-(prophet)» «king-saul» «king-david» 52 due ordinary early ↔
      52 ≤ due ∧ early = true := by
  rw [feasible_iff]
  simp [Nat.not_le.mpr young]

theorem exactly_when_helpful (age due ordinary : Nat) :
    (possible «samuel-(prophet)» «king-saul» «king-david» age due ordinary true ∧
    ¬ possible «samuel-(prophet)» «king-saul» «king-david» age due ordinary false) ↔
      age ≤ due ∧ age < ordinary := by
  rw [feasible_iff, feasible_iff]
  simp
  omega

theorem waiting_is_insufficient (due ordinary : Nat) (late : due < ordinary) :
    ¬ ∃ age, possible «samuel-(prophet)» «king-saul» «king-david» age due ordinary false := by
  rintro ⟨age,h⟩
  rw [feasible_iff] at h
  simp at h
  omega

theorem no_slack (t : Clock) (due : Nat)
    (h : order t «samuel-(prophet)» «king-saul» «king-david» due)
    (tight : t «samuel-(prophet)» = due) :
    t «king-saul» = due ∧ t «king-david» = due := by
  unfold order at h
  omega

/-- The amount needed if each transition takes a distinct clock interval. -/
theorem strict_spacing (age due : Nat) :
    (∃ t : Clock, t «samuel-(prophet)» = age ∧
      t «samuel-(prophet)» < t «king-saul» ∧
      t «king-saul» < t «king-david» ∧ t «king-david» ≤ due) ↔
      age + 2 ≤ due := by
  constructor
  · rintro ⟨t,h₁,h₂,h₃,h₄⟩
    omega
  · intro h
    refine ⟨fun p => if p = «samuel-(prophet)» then age else
      if p = «king-saul» then age + 1 else age + 2, ?_⟩
    simp [«samuel-(prophet)», «king-saul», «king-david», h]

/-- The precedents are a reason for a petition. They do not by themselves
imply that every third person's work will last throughout that person's life. -/
def lasts (life work : Clock) (p : Person) : Prop := life p ≤ work p

theorem precedents_alone :
    ∃ life work : Clock, lasts life work moses ∧ lasts life work aaron ∧
      ¬ lasts life work «samuel-(prophet)» := by
  refine ⟨fun _ => 1, fun p => if p = «samuel-(prophet)» then 0 else 1, ?_⟩
  simp [lasts, moses, aaron, «samuel-(prophet)»]

/-- Model the additional premise by transferring the property, not
equating any of their dates. -/
theorem with_analogy (life work : Clock) (t : Clock) (due : Nat)
    (hm : lasts life work moses) (ha : lasts life work aaron)
    (transfer : lasts life work moses → lasts life work aaron →
      lasts life work «samuel-(prophet)»)
    (person : life «samuel-(prophet)» = t «samuel-(prophet)»)
    (reign : work «samuel-(prophet)» = t «king-saul»)
    (separate : t «king-saul» ≤ t «king-david») (ontime : t «king-david» ≤ due) :
    t «samuel-(prophet)» ≤ due := by
  have hp := transfer hm ha
  unfold lasts at hp
  rw [person,reign] at hp
  exact deadline t due ⟨hp,separate,ontime⟩

/-- The external explanation in 5b:7 supplies no premise connecting
a person's situation with individual wrongdoing. -/
theorem suspicion_not_entailed (age due ordinary : Nat) (fits : age ≤ due) :
    ∃ blame : Person → Prop,
      possible «samuel-(prophet)» «king-saul» «king-david» age due ordinary true ∧
      ¬ blame «samuel-(prophet)» := by
  exact ⟨fun _ => False, (feasible_iff _ _ _ _).mpr ⟨fits, Or.inr rfl⟩, id⟩

end Talmud.Succession
