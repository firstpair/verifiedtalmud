import VerifiedTalmud.Catalog

/-!
Sanhedrin 89a:17–23 and 89b:2. Separate the content of a message,
its wording, its recipient and the task of its recipient. The test
of diction is a necessary condition in the argument. It is never
used here as sufficient evidence of a message's authenticity.
-/
namespace Talmud.Diction
open Catalog

structure Utterance where
  speaker : Person
  text : String

def compatible (a b : Utterance) := a.text = b.text → a.speaker = b.speaker

def rule (p : Person) (a b : Utterance) :=
  (p = «rabbi-yitzhak» ∨ p = yehoshafat) ∧ compatible a b

theorem same_test (a b : Utterance) :
    rule «rabbi-yitzhak» a b ↔ rule yehoshafat a b := by simp [rule]

theorem same_message :
    rule «rabbi-yitzhak» ⟨obadiah,"זדון לבך השיאך"⟩
      ⟨jeremiah,"תפלצתך השיא אותך זדון לבך"⟩ ∧
    ¬ rule «rabbi-yitzhak» ⟨obadiah,"זדון לבך"⟩ ⟨jeremiah,"זדון לבך"⟩ := by
  simp [rule,compatible,show obadiah ≠ jeremiah by decide]

theorem one_voice (p : Person) (line : String)
    (different : p ≠ «zedekiah-the-son-of-chenaanah») :
    ¬ rule yehoshafat ⟨p,line⟩ ⟨«zedekiah-the-son-of-chenaanah»,line⟩ := by
  simp [rule,compatible,different]

def distinguishable (group : List Utterance) :=
  ∀ a ∈ group, ∀ b ∈ group, compatible a b

theorem at_most_one (group : List Utterance) (ok : distinguishable group)
    (same : ∀ a ∈ group, ∀ b ∈ group, a.text = b.text) :
    ∀ a ∈ group, ∀ b ∈ group, a.speaker = b.speaker := by
  exact fun a ha b hb => ok a ha b hb (same a ha b hb)

theorem compatible_subgroup (whole part : List Utterance)
    (ok : distinguishable whole) (sub : ∀ a ∈ part, a ∈ whole) :
    distinguishable part :=
  fun a ha b hb => ok a (sub a ha) b (sub b hb)

theorem no_individual_verdict (a b : Utterance)
    (diff : a.speaker ≠ b.speaker) (same : a.text = b.text) :
    ¬ distinguishable [a,b] ∧ distinguishable [a] ∧ distinguishable [b] := by
  refine ⟨fun h => diff (h a (by simp) b (by simp) same),?_,?_⟩ <;>
    simp [distinguishable,compatible]

/- 89a:20–21. Fix the inferred message at issue and the person to
   whom the premise was given. The ability to derive a conclusion is
   distinct from being commissioned to deliver it. -/
def recipient (reader premiseRecipient candidate : Person) (valid : Bool) :=
  reader = abaye ∧ valid = true ∧ premiseRecipient = candidate

theorem attribution (p : Person) (ok : Bool) :
    recipient abaye jeremiah p ok ↔ ok = true ∧ p = jeremiah := by
  simp [recipient,eq_comm]

theorem unchanged_exclusion (ok : Bool) :
    ¬ recipient abaye jeremiah «hanania-b-azzur» ok ∧
    ¬ recipient «rav-pappa» jeremiah «hanania-b-azzur» ok := by
  simp [recipient,show jeremiah ≠ «hanania-b-azzur» by decide,show «rav-pappa» ≠ abaye by decide]

theorem where_they_differ (p : Person) (valid : Bool) :
    (recipient abaye jeremiah p valid ∧ ¬ recipient «rav-pappa» jeremiah p valid) ↔
    valid = true ∧ p = jeremiah := by
  simp [attribution,show ∀ q b, ¬ recipient «rav-pappa» jeremiah q b from
    fun _ _ h => (by decide : «rav-pappa» ≠ abaye) h.1]

/- 89a:23–89b:2. Compare a failure to deliver a message with failure
   to observe one's own instruction. Test each duty separately. -/
inductive Duty | deliver | observe deriving DecidableEq
open Duty

def omitted (p : Person) (d : Duty) :=
  (p = jonah ∧ d = deliver) ∨ (p = iddo ∧ d = observe)

theorem independent_duties :
    (∃ p, omitted p deliver ∧ ¬ omitted p observe) ∧
    (∃ p, omitted p observe ∧ ¬ omitted p deliver) := by
  refine ⟨⟨jonah,?_⟩,⟨iddo,?_⟩⟩ <;> simp [omitted,show jonah ≠ iddo by decide,
    show iddo ≠ jonah by decide]

theorem different_examples (d e : Duty) (h : omitted jonah d) (i : omitted iddo e) :
    d ≠ e := by
  simp [omitted,show jonah ≠ iddo by decide,show iddo ≠ jonah by decide] at h i
  simp [h,i]
end Talmud.Diction
