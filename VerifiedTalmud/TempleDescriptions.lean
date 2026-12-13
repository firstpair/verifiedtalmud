import VerifiedTalmud.Catalog

namespace Talmud.TempleDescriptions
open Catalog

/- SOURCE: Tamid 29a:6–13. Rava explicitly labels two examples.
Yannai bar Nahmani reports Shmuel's three examples and the Gemara
specifically excludes the cup from them. MODELING: completion is
an arbitrary assignment on the four examples, constrained only
by positive statements for Rava. No denial follows from silence. -/
inductive Example where | heap | cup | vine | curtain
  deriving DecidableEq
open Example

def stated (speaker : Person) (e : Example) : Prop :=
  speaker = rava ∧ (e = heap ∨ e = cup)

def listed (reporter authority : Person) (e : Example) : Prop :=
  reporter = «rabbi-yannai-bar-nahmani» ∧ authority = «shmuel-(amora)» ∧
    e ∈ [heap, vine, curtain]

theorem overlap (e : Example) :
    (stated rava e ∧ listed «rabbi-yannai-bar-nahmani» «shmuel-(amora)» e) ↔
      e = heap := by
  cases e <;> unfold stated listed <;> decide

theorem cup_dispute (e : Example) :
    (stated rava e ∧ ¬ listed «rabbi-yannai-bar-nahmani» «shmuel-(amora)» e) ↔
      e = cup := by
  cases e <;> unfold stated listed <;> decide

def compatible (speaker : Person) (choices : Example → Prop) :=
  ∀ e, stated speaker e → choices e

theorem unstated (e : Example) :
    (∃ p q, compatible rava p ∧ compatible rava q ∧ p e ∧ ¬ q e) ↔
      e = vine ∨ e = curtain := by
  constructor
  · rintro ⟨p, q, _, hq, _, hn⟩
    have no : ¬ stated rava e := fun h => hn (hq e h)
    cases e <;> simp [stated] at *
  · intro h
    refine ⟨fun _ => True, stated rava, fun _ _ => trivial, fun _ h => h, trivial, ?_⟩
    rcases h with rfl | rfl <;> unfold stated <;> decide

theorem minimal_difference :
    ∃ p, compatible rava p ∧ ∀ e,
      (p e ↔ listed «rabbi-yannai-bar-nahmani» «shmuel-(amora)» e) ↔ e ≠ cup := by
  refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩
  intro e
  cases e <;> unfold listed <;> decide

/- SOURCE: 29b:2–3. Arithmetic of the narrated dimensions and
thread counts, without asserting an actual weight or head count.
The Rabban Shimon label follows the catalog's later namesake by
convention. The source identifies his informant as the deputy. -/
def description (reporter source : Person) (strands threads length width : Nat) : Prop :=
  reporter = «rabban-shimon-b-gamliel-(ii)» ∧ source = «rabbi-shimon-the-deputy» ∧
    strands = 72 ∧ threads = 24 ∧ length = 40 ∧ width = 20

theorem one_curtain (s t l w : Nat)
    (h : description «rabban-shimon-b-gamliel-(ii)» «rabbi-shimon-the-deputy» s t l w) :
    s*t = 1728 ∧ l*w = 800 ∧ l = 2*w := by
  rcases h with ⟨_, _, rfl, rfl, rfl, rfl⟩
  decide

theorem annual_totals (s t l w years : Nat)
    (h : description «rabban-shimon-b-gamliel-(ii)» «rabbi-shimon-the-deputy» s t l w) :
    (2*years)*(s*t) = 3456*years ∧ (2*years)*(l*w) = 1600*years := by
  obtain ⟨a, b, _⟩ := one_curtain _ _ _ _ h
  rw [a, b]
  omega

/- SOURCE: 29b:4–9. The physical and settlement considerations are
tested separately. On the knot explanation the baraita distinguishes
internal from external knots. Assignment to Rabbi Eliezer follows
the English witness. The Hebrew at 29b:7 uses "one says". -/
def knotTest (explainer : Person) (teacher : Option Person) (inside outside : Bool) : Prop :=
  explainer = «rav-pappa» ∧ inside = false ∧
    (teacher = none ∨ (teacher = some Person.eliezer ∧ outside = false))

theorem knot_difference (inside outside : Bool) :
    (knotTest «rav-pappa» none inside outside ∧
     ¬ knotTest «rav-pappa» (some Person.eliezer) inside outside) ↔
      inside = false ∧ outside = true := by
  cases inside <;> cases outside <;> unfold knotTest <;> decide

inductive Tree where | fig | palm
  deriving DecidableEq
open Tree

/-- Only the settlement objection for the two examples in 29b:8–9. -/
def settlement (speaker : Person) (bearsFruit : Tree → Bool) (tree : Tree) : Prop :=
  speaker = «rav-aha-b-yaakov» ∧ bearsFruit tree = false

theorem parallel_resolution (fruit : Tree → Bool) :
    (settlement «rav-aha-b-yaakov» fruit fig ∧ settlement «rav-aha-b-yaakov» fruit palm) ↔
      ∀ tree, fruit tree = false := by
  simp only [settlement, true_and]
  exact ⟨fun h t => by cases t; exact h.1; exact h.2, fun h => ⟨h fig, h palm⟩⟩

/- SOURCE: 29b:10–30a:1. Rahava's example supplies the missing
nonfruiting fig. The example by itself says nothing about a palm. -/
def instanceFig (speaker : Person) (fruit : Tree → Bool) :=
  speaker = rahava ∧ fruit fig = false

theorem fig_scope :
    (∀ f, instanceFig rahava f → settlement «rav-aha-b-yaakov» f fig) ∧
    (∃ f, instanceFig rahava f ∧ ¬ settlement «rav-aha-b-yaakov» f palm) := by
  refine ⟨fun _ h => ⟨rfl, h.2⟩, fun t => decide (t = palm), ?_⟩
  unfold instanceFig settlement
  decide

theorem separate_objections :
    ∃ f, instanceFig rahava f ∧ settlement «rav-aha-b-yaakov» f fig ∧
      ∃ inside outside, ¬ knotTest «rav-pappa» none inside outside ∧
        ¬ knotTest «rav-pappa» (some Person.eliezer) inside outside := by
  exact ⟨fun _ => false, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, true, false,
    by unfold knotTest; decide⟩

end Talmud.TempleDescriptions
