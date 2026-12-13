import VerifiedTalmud.Catalog

namespace Talmud.LocalValuation
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Maaser Sheni 4:1:1–6,12.
Prices are whole units in one common denomination for the same lot.
A price after transport does not confer permission to initiate transport. -/

inductive Status where | certain | doubtful
  deriving DecidableEq

/-- SOURCE: The local price after the move, with Abba Ḥilfai's exception
for demai. We represent the cheap quote in a two-price comparison. -/
def quote (speaker : Person) (s : Status) (origin here : Nat) : Nat :=
  if speaker = «abba-hilfai-the-small-town-man» ∧ s = .doubtful
  then min origin here else here

theorem benefit_exactly_on_rise (a b : Nat) :
    quote «abba-hilfai-the-small-town-man» .doubtful a b <
    quote «abba-hilfai-the-small-town-man» .certain a b ↔ a < b := by
  simp [quote]
  omega

theorem reverse_route (a b : Nat) (s : Status) :
    quote «abba-hilfai-the-small-town-man» s a b =
    quote «abba-hilfai-the-small-town-man» s b a ↔ s = .doubtful ∨ a = b := by
  cases s <;> simp [quote] <;> omega

/-- DISPUTE: retain the cheap quote because the goods could once have
sold that cheaply, or appeal to what returning them would achieve now?
Compare the old and new home quotes at a fixed destination price.
This models the test in 4:1:4, not a rule of repeated revaluation. -/
def returnQuote (p : Person) (homeNow here : Nat) :=
  quote p .doubtful homeNow here

theorem test_increase (old now here : Nat) (rise : old ≤ now) :
    (quote «abba-hilfai-the-small-town-man» .doubtful old here <
      returnQuote «abba-hilfai-the-small-town-man» now here) ↔
    old < here ∧ old < now := by
  simp [returnQuote,quote]
  omega

theorem increase_capped (old now here : Nat) (low : old ≤ here) (rise : old ≤ now) :
    returnQuote «abba-hilfai-the-small-town-man» now here -
      quote «abba-hilfai-the-small-town-man» .doubtful old here =
      min (now - old) (here - old) := by
  simp [returnQuote,quote]
  omega

/-- The date redemption in Rome gives a home quote, without saying
that the price at home changed. Both readings can fit it. -/
theorem dates_do_not_settle (home rome : Nat) (cheap : home < rome) :
    quote «abba-hilfai-the-small-town-man» .doubtful home rome = home ∧
    returnQuote «abba-hilfai-the-small-town-man» home rome = home ∧
    ∃ later, home < later ∧ returnQuote «abba-hilfai-the-small-town-man» later rome ≠ home := by
  refine ⟨?_, ?_, rome, cheap, ?_⟩ <;> simp [returnQuote,quote] <;> omega

/-- SOURCE: valuation as ordinary produce, even in Rabbi Saul's public
knowledge case. The question tests a possible discount. -/
def publicAnswer (asker : Person) (ordinary amount : Nat) : Prop :=
  asker = «rebbi-saul» ∧ ordinary ≤ amount

theorem public_knowledge (ordinary restricted : Nat) :
    (∃ amount, restricted ≤ amount ∧
      ¬ publicAnswer «rebbi-saul» ordinary amount) ↔ restricted < ordinary := by
  simp [publicAnswer]
  constructor
  · rintro ⟨amount,h,k⟩
    omega
  · intro h
    exact ⟨restricted,Nat.le_refl _,h⟩

/-- SOURCE: three buyers, including one non-Jew or one owner.
MODELING: disjoint roles in a panel of three different buyers. The
answer "separately" is read as excluding simultaneous exceptions. -/
structure Panel where
  regular : Nat
  gentile : Nat
  owner : Nat
  size : regular + gentile + owner = 3

def separate (authority : Person) (c : Panel) : Prop :=
  authority = «rabbi-yochanan-b-napacha» ∧
    ((c.gentile ≤ 1 ∧ c.owner = 0) ∨ (c.gentile = 0 ∧ c.owner ≤ 1))

def combined (asker : Person) (c : Panel) : Prop :=
  asker = «rabbi-yonah» ∧ c.gentile ≤ 1 ∧ c.owner ≤ 1

theorem regular_majority (c : Panel) :
    separate «rabbi-yochanan-b-napacha» c ↔ 2 ≤ c.regular := by
  have n := c.size
  simp [separate]
  omega

theorem only_mixed_panel (c : Panel) :
    (combined «rabbi-yonah» c ∧ ¬ separate «rabbi-yochanan-b-napacha» c) ↔
    c.regular = 1 ∧ c.gentile = 1 ∧ c.owner = 1 := by
  have n := c.size
  simp [separate,combined]
  omega

theorem can_select (r g o : Nat) :
    (∃ c : Panel, c.regular ≤ r ∧ c.gentile ≤ g ∧ c.owner ≤ o ∧
      separate «rabbi-yochanan-b-napacha» c) ↔ 2 ≤ r ∧ 3 ≤ r + g + o := by
  constructor
  · rintro ⟨c,hr,hg,ho,h⟩
    have n := c.size
    rw [regular_majority] at h
    omega
  · intro h
    by_cases hr : 3 ≤ r
    · exact ⟨⟨3,0,0,rfl⟩,hr,Nat.zero_le _,Nat.zero_le _,(regular_majority _).mpr (by decide)⟩
    by_cases hg : 1 ≤ g
    · exact ⟨⟨2,1,0,rfl⟩,h.1,hg,Nat.zero_le _,(regular_majority _).mpr (by decide)⟩
    have ho : 1 ≤ o := by omega
    exact ⟨⟨2,0,1,rfl⟩,h.1,Nat.zero_le _,ho,(regular_majority _).mpr (by decide)⟩

end Talmud.LocalValuation
