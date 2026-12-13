import VerifiedTalmud.Catalog

namespace Talmud.SabbathTrust
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Demai 4:1–2.
Keep permission to rely temporarily distinct from factual certainty
that the lot was tithed. Exclude prior stipulations from the first case. -/

inductive Reason where
  | honor (source : Person)
  | awe (reporter source : Person)

structure Purchase where
  forgot : Bool
  askedOnSabbath : Bool
  eatingOnSabbath : Bool
  confirmed : Nat → Prop

/-- DISPUTE: predictions from the competing explanations of the concession.
An affirmative answer is required in both. Segment 2 explicitly tests the
honor explanation against a baraita excluding weekday inquiries. -/
def rely (r : Reason) (x : Purchase) (lot : Nat) : Prop :=
  x.forgot ∧ x.eatingOnSabbath ∧ x.confirmed lot ∧
    match r with
    | .honor p => p = «rabbi-yochanan-b-napacha»
    | .awe p q => p = «rav-bivi» ∧ q = «rabbi-chanina-b-chama» ∧ x.askedOnSabbath

theorem separating_case (x : Purchase) (i : Nat) :
    (¬ (rely (.honor «rabbi-yochanan-b-napacha») x i ↔
        rely (.awe «rav-bivi» «rabbi-chanina-b-chama») x i)) ↔
    x.forgot ∧ x.eatingOnSabbath ∧ x.confirmed i ∧ x.askedOnSabbath = false := by
  simp [rely]

theorem two_lots (i j : Nat) :
    (∃ x, rely (.awe «rav-bivi» «rabbi-chanina-b-chama») x i ∧
      ¬ rely (.honor «rabbi-yochanan-b-napacha») x j) ↔ i ≠ j := by
  constructor
  · rintro ⟨x,⟨f,s,c,_⟩,no⟩ rfl
    exact no ⟨f,s,c,rfl⟩
  · intro h
    refine ⟨⟨true,true,true,fun k => i = k⟩,?_,?_⟩ <;> simp [rely,h]

/-- The explicit concern about one who does not fear the Sabbath prevents
turning an affirmative answer into an unconditional fact. -/
def credible (reporter : Person) (x : Purchase) (awe : Bool) (tithed : Nat → Prop) : Prop :=
  reporter = «rav-bivi» ∧
  (awe = true → x.askedOnSabbath = true → ∀ i, x.confirmed i → tithed i)

theorem unreliable_possible (x : Purchase) (i : Nat) (fear : Bool)
    (h : rely (.awe «rav-bivi» «rabbi-chanina-b-chama») x i) :
    (∃ t, credible «rav-bivi» x fear t ∧ ¬ t i) ↔ fear = false := by
  obtain ⟨_,_,yes,_,_,sat⟩ := h
  constructor
  · rintro ⟨t,⟨_,truth⟩,no⟩
    cases fear
    · rfl
    · exact False.elim (no (truth rfl sat i yes))
  · intro f
    refine ⟨fun _ => False,⟨rfl,?_⟩,id⟩
    simp [f]

/-- SOURCE: 4:1:6. On the qualified reading, adjacent sacred days with
no intervening opportunity to tithe permit carryover even if distinct.
Apply the stated advance intention requirement to both alternatives. -/
def carry (p q : Person) (intended oneSanctity interval : Bool) : Prop :=
  p = «rabbi-yonah» ∧ q = «rav-zera» ∧ intended ∧ (oneSanctity ∨ interval = false)

theorem when_sanctity_matters (intent gap : Bool) :
    (¬ (carry «rabbi-yonah» «rav-zera» intent true gap ↔
      carry «rabbi-yonah» «rav-zera» intent false gap)) ↔ intent ∧ gap := by
  cases intent <;> cases gap <;> simp [carry]

theorem no_gap_inconclusive (intent : Bool) :
    (∀ one, carry «rabbi-yonah» «rav-zera» intent one false) ↔ intent = true := by
  simp [carry]

/-- SOURCE: 4:2:1–2. A vow and doubt about the host are fixed.
The question whether the second invitation counts as the first if the
guest never came is left open. Model the two possible counters. -/
inductive Count where | invitations | attendances

def guest (reporter source : Person) (c : Count) (previous missed : Nat)
    (occasion assurance : Bool) : Prop :=
  reporter = «rabbi-yannai-b-yishmael» ∧ source = «rabbi-yochanan-b-napacha» ∧
    occasion ∧ assurance ∧
    match c with
    | .invitations => previous = 0
    | .attendances => previous = missed

theorem second_as_first (n m : Nat) (bound : m ≤ n) (named says : Bool) :
    (¬ (guest «rabbi-yannai-b-yishmael» «rabbi-yochanan-b-napacha» .invitations n m named says ↔
      guest «rabbi-yannai-b-yishmael» «rabbi-yochanan-b-napacha» .attendances n m named says)) ↔
      named ∧ says ∧ 0 < n ∧ n = m := by
  cases named <;> cases says <;> simp [guest] <;> omega

theorem peace_alone (c : Count) (n m : Nat) (occasion : Bool) :
    (guest «rabbi-yannai-b-yishmael» «rabbi-yochanan-b-napacha» c n m occasion true ∧
     ¬ guest «rabbi-yannai-b-yishmael» «rabbi-yochanan-b-napacha» c n m occasion false) ↔
    occasion ∧ (match c with | .invitations => n = 0 | .attendances => n = m) := by
  cases c <;> simp [guest]

/-- 4:1:1,10. Keep two special events distinct from the ordinary
forgotten purchase. A yes answer is still required in each special case. -/
inductive Event where | ordinary | returned | burned
  deriving DecidableEq

def special (p : Person) (e : Event) (answer : Bool) : Prop :=
  p = «rabbi-shimon-shezuri» ∧ e ≠ .ordinary ∧ answer

theorem weekday_difference (p : Purchase) (i : Nat) (weekday : p.eatingOnSabbath = false)
    (e : Event) (yes : Bool) :
    (special «rabbi-shimon-shezuri» e yes ∧
      ¬ rely (.honor «rabbi-yochanan-b-napacha») p i) ↔
    (e = .returned ∨ e = .burned) ∧ yes := by
  cases e <;> simp [special,rely,weekday]

theorem no_inference_from_return :
    ∃ view : Event → Bool → Prop,
      (∀ yes, view .returned yes ↔ special «rabbi-shimon-shezuri» .returned yes) ∧
      (∀ yes, ¬ view .ordinary yes) ∧
      ¬ (view .burned true ↔ special «rabbi-shimon-shezuri» .burned true) := by
  refine ⟨fun e yes => e = .returned ∧ yes,?_,?_,?_⟩ <;> simp [special]

end Talmud.SabbathTrust
