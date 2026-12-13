import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Demai and Maasrot

Trust in a person's conduct, the recipient's duty to tithe, and the
ability to set aside a portion of one loaf for another are separate tests.
-/

namespace Talmud.Demai
open Catalog

/-! ## Admission and later suspicion, Demai 2:2:1–4 -/

inductive Stage
  | admission | later

/-- SOURCE: Rabbi Yohanan's report limits Rabbi Yehuda's exception
to the later stage. An initial reservation prevents admission.
The anonymous rule extends suspicion to every matter. Rabbi Yehuda
confines it to the matter in question.
MODELING: the predicate marks reservations at admission and grounds
for suspicion later. All other requirements are assumed satisfied. -/
def reliable {α : Type} (voice : Option Person) (stage : Stage)
    (flag : α → Prop) (task : α) : Prop :=
  (∀ t, ¬ flag t) ∨
  (voice = some «rabbi-yehudah-b-ilai» ∧ stage = .later ∧ ¬ flag task)

theorem exception_iff {α : Type} (stage : Stage) (flag : α → Prop) (task : α) :
    (reliable (some «rabbi-yehudah-b-ilai») stage flag task ∧
      ¬ reliable none stage flag task) ↔
      stage = .later ∧ ¬ flag task ∧ ∃ t, flag t := by
  simp [reliable]
  grind

theorem partial_trust_iff {α : Type} (stage : Stage) (flag : α → Prop) :
    (∃ a b, reliable (some «rabbi-yehudah-b-ilai») stage flag a ∧
      ¬ reliable (some «rabbi-yehudah-b-ilai») stage flag b) ↔
    stage = .later ∧ (∃ a, ¬ flag a) ∧ ∃ b, flag b := by
  simp only [reliable, eq_self, true_and]
  constructor
  · rintro ⟨a, b, yes, no⟩
    rcases yes with h | ⟨late, clean⟩
    · exact False.elim (no (.inl h))
    · exact ⟨late, ⟨a, clean⟩, b, Classical.byContradiction
        (fun h => no (.inr ⟨late, h⟩))⟩
  · rintro ⟨late, ⟨a, clean⟩, b, bad⟩
    refine ⟨a, b, .inr ⟨late, clean⟩, ?_⟩
    rintro (all | ⟨_, h⟩)
    · exact all b bad
    · exact h bad

inductive Conduct
  | eating | serving

theorem eating_and_serving :
    let concern := fun x : Conduct => x = .eating
    ¬ reliable (some «rabbi-yehudah-b-ilai») .admission concern .serving ∧
    reliable (some «rabbi-yehudah-b-ilai») .later concern .serving ∧
    ¬ reliable (some «rabbi-yehudah-b-ilai») .later concern .eating := by
  simp [reliable]

/-! ## Sending produce, Maasrot 2:1:6 and Demai 2:2:5 -/

/-- DISPUTE: Rabbi prefers separation from distant produce to the
risk of feeding untithed produce to an am ha'aretz. Rabban Shimon
ben Gamliel does not presume such separation. Keep his generation
unspecified, as the proper-name link is ambiguous.
MODELING: isolate the proposed reasoning reported by Rabbi Zeira.
This model does not settle the subsequent objection by Rabbi Yonah
about how the recipient is classified. -/
inductive Reason
  | avoidFeedingTevel | requireProximity

def authority : Reason → Option Person
  | .avoidFeedingTevel => some «rabi»
  | .requireProximity => none

inductive Recipient
  | haver | amHaaretz

/-- A haver is the source. In the first argument, presuming remote
separation is limited to protecting a recipient who may eat untithed
produce. The second argument never presumes remote separation. -/
def mustTithe (r : Reason) (toWhom : Recipient) : Prop :=
  ¬ (r = .avoidFeedingTevel ∧ toWhom = .amHaaretz)

theorem basket_disagreement (r : Reason) (named : authority r = some «rabi»)
    (toWhom : Recipient) :
    (mustTithe .requireProximity toWhom ∧ ¬ mustTithe r toWhom) ↔
      toWhom = .amHaaretz := by
  cases r
  · simp [mustTithe]
  · contradiction

/-- SOURCE: in Maasrot Rabbi Zeira draws the conclusion from both
arguments. In Demai he and Rabbi Yasa report it in Rabbi Yohanan's
name. Compare only the ordinary transfer between two haverim.
No explicit assurance, stipulation, or special market case is assumed. -/
def demaiCase (p : Person) (toWhom : Recipient) : Prop :=
  p = «rabbi-yochanan-b-napacha» ∧ toWhom = .haver

def bothReasons (p : Person) (toWhom : Recipient) : Prop :=
  p = «rav-zera» ∧ ∀ r, mustTithe r toWhom

theorem recipients_agree (toWhom : Recipient) :
    bothReasons «rav-zera» toWhom ↔ demaiCase «rabbi-yochanan-b-napacha» toWhom := by
  cases toWhom
  · simp [bothReasons, mustTithe, demaiCase]
  · simp [bothReasons, mustTithe, demaiCase]

theorem agreement_cannot_identify (r : Reason) (named : authority r = some «rabi») :
    mustTithe r .haver ∧ mustTithe .requireProximity .haver ∧
      ¬ (∀ toWhom, mustTithe r toWhom ↔ mustTithe .requireProximity toWhom) := by
  have diff := (basket_disagreement r named .amHaaretz).mpr rfl
  exact ⟨fun h => (by cases h.2), fun h => (by cases h.2),
    fun h => diff.2 ((h _).mpr diff.1)⟩

/-! ## Buying loaves, Demai 5:3:1,3 -/

/-- SOURCE: take the concluding comparison in 5:3:3. Rabbi Yehuda
and Rabbi Shimon both allow separating challah. For terumat maaser
Rabbi Yehuda distinguishes days, Rabbi Shimon even oven batches.
MODELING: one baker, the impure preparation in the discussion,
ordinary loaves, yesterday and today. Batch numbers are local to
each day. No borrowed finished loaves or merchant purchases. -/
structure Loaf where
  today : Bool
  batch : Nat

inductive Portion
  | challah | titheOffering

def canCover (p : Person) (kind : Portion) (a b : Loaf) : Prop :=
  kind = .challah ∨
    (a.today = b.today ∧ (p = «rabbi-yehudah-b-ilai» ∨ a.batch = b.batch))

theorem loaves_differ_iff (kind : Portion) (a b : Loaf) :
    (canCover «rabbi-yehudah-b-ilai» kind a b ∧
      ¬ canCover «shimon-bar-yochai» kind a b) ↔
    kind = .titheOffering ∧ a.today = b.today ∧ a.batch ≠ b.batch := by
  cases kind <;> simp [canCover,
    show «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» by decide] <;> grind

theorem one_for_all (a : Loaf) (others : List Loaf)
    (h : ∀ b ∈ others, canCover «rabbi-yehudah-b-ilai» .titheOffering a b) :
    (∀ b ∈ others, canCover «shimon-bar-yochai» .titheOffering a b) ↔
      ∀ b ∈ others, a.batch = b.batch := by
  simp [canCover, show «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» by decide] at *
  exact ⟨fun all b mem => (all b mem).2, fun all b mem => ⟨h b mem, all b mem⟩⟩

end Talmud.Demai
