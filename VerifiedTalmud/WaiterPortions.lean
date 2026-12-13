import VerifiedTalmud.Catalog

namespace Talmud.WaiterPortions
open Catalog
set_option autoImplicit false

/-! The text leaves Avuh's and Minyamin's practices unassigned.
Count types of food rather than quantity or serving time. -/
inductive Reading where | avuhAll | minyaminAll
def generous : Reading → Person
  | .avuhAll => «avuah-b-ihi»
  | .minyaminAll => «minyamin-b-ihi»

def varieties (r : Reading) (p : Person) (served : Nat) :=
  if p = generous r then served else 1

theorem total (r : Reading) (n : Nat) :
    varieties r «avuah-b-ihi» n + varieties r «minyamin-b-ihi» n = n+1 := by
  have h : «avuah-b-ihi» ≠ «minyamin-b-ihi» := by decide
  cases r <;> simp [varieties,generous,h,Ne.symm h] <;> omega

theorem identify (r : Reading) (n : Nat) (h : 1 < n) :
    varieties r «avuah-b-ihi» n > varieties r «minyamin-b-ihi» n ↔
    generous r = «avuah-b-ihi» := by
  have k : «avuah-b-ihi» ≠ «minyamin-b-ihi» := by decide
  cases r <;> simp [varieties,generous,k,Ne.symm k] <;> omega

theorem tie (r : Reading) (n : Nat) :
    varieties r «avuah-b-ihi» n = varieties r «minyamin-b-ihi» n ↔ n = 1 := by
  have h : «avuah-b-ihi» ≠ «minyamin-b-ihi» := by decide
  cases r <;> simp [varieties,generous,h,Ne.symm h] <;> omega

theorem ambiguity (n : Nat) :
    ¬ ∃ f : Nat → Person, ∀ r, f (varieties r «avuah-b-ihi» n +
      varieties r «minyamin-b-ihi» n) = generous r := by
  simp only [total]
  rintro ⟨f,h⟩
  exact (by decide : «avuah-b-ihi» ≠ «minyamin-b-ihi»)
    ((h .avuhAll).symm.trans (h .minyaminAll))

/-- The separate report about timing explicitly links early
service to speaking with Elijah, without assigning either name. -/
inductive Practice where | early | late
def interlocutor : Practice → Option Person
  | .early => some «elijah»
  | .late => none

theorem timing_independent (r : Reading) (p : Person) (n : Nat) :
    ¬ ∃ f : Nat → Option Person, ∀ t, f (varieties r p n) = interlocutor t := by
  rintro ⟨f,h⟩
  exact (by decide : some «elijah» ≠ none) ((h .early).symm.trans (h .late))

inductive Food where | fatty | aged
def exceptionBy (p : Person) (f : Food) (summer : Prop) :=
  p = «rav-chisda» ∨ (p = «rava» ∧ (f = .fatty ∨ summer))

theorem later_limit (f : Food) (s : Prop) :
    exceptionBy «rav-chisda» f s ∧ ¬exceptionBy «rava» f s ↔
    f = .aged ∧ ¬s := by
  have h : «rava» ≠ «rav-chisda» := by decide
  cases f <;> simp [exceptionBy,h]

end Talmud.WaiterPortions
