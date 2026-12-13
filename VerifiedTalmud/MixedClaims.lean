import VerifiedTalmud.Catalog

namespace Talmud.MixedClaims
open Catalog

/- SOURCE: Jerusalem Shevuot 6:4:1–2. Compare the opening
report of Rabbi Ammi in Rabbi Yohanan's name with the report
of Resh Lakish. Distinguish a dispute from a unanimous result.
Do not silently assign the sides of a disagreement, or harmonize
the variant wording in which Rabban Gamliel appears. -/
inductive Plea where | substituted | oneOfTwo
  deriving DecidableEq
open Plea

inductive Answer where | agreeExempt | split | agreeLiable
  deriving DecidableEq
open Answer

def account (via source : Person) (p : Plea) (a : Answer) :=
  (via = «rabbi-ammi» ∧ source = «rabbi-yochanan-b-napacha» ∧
    a = if p = substituted then split else agreeExempt) ∨
  (via = «rabbi-shimon-b-lakish» ∧ source = via ∧
    a = if p = substituted then agreeLiable else split)

def permits (a : Answer) (liable : Prop) :=
  a = split ∨ (a = agreeLiable ∧ liable) ∨ (a = agreeExempt ∧ ¬ liable)

theorem distinct_scope (p : Plea) (a b : Answer)
    (x : account «rabbi-ammi» «rabbi-yochanan-b-napacha» p a)
    (y : account «rabbi-shimon-b-lakish» «rabbi-shimon-b-lakish» p b) :
    a ≠ b ∧ (a = split ↔ b ≠ split) := by
  have ne : «rabbi-ammi» ≠ «rabbi-shimon-b-lakish» := by decide
  cases p <;> simp [account,ne,Ne.symm ne] at x y <;> simp [x,y]

theorem common_outcomes (p : Plea) (a b : Answer) (liable : Prop)
    (x : account «rabbi-ammi» «rabbi-yochanan-b-napacha» p a)
    (y : account «rabbi-shimon-b-lakish» «rabbi-shimon-b-lakish» p b) :
    (permits a liable ∧ permits b liable) ↔ (liable ↔ p = substituted) := by
  have ne : «rabbi-ammi» ≠ «rabbi-shimon-b-lakish» := by decide
  cases p <;> simp [account,ne,Ne.symm ne] at x y <;> simp [permits,x,y]

theorem scope_from_minority (p : Plea) (a : Answer) (via teacher : Person)
    (h : account via teacher p a) (liability : permits a True) (exemption : permits a False) :
    (p = substituted ↔ teacher = «rabbi-yochanan-b-napacha») ∧
    (p = oneOfTwo ↔ teacher = «rabbi-shimon-b-lakish») := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> cases p <;>
    simp [permits,ne,Ne.symm ne] at liability exemption ⊢

/- SOURCE: compare the quoted "jars of oil" with a claim
explicitly including both jars and oil. The reply admits jars.
The test is whether the admission belongs to the claim, not
every prerequisite for the oath. -/
inductive Phrase where | both | jarsOfOil | oilOnly
  deriving DecidableEq
open Phrase

def includesJars (p : Option Person) (q : Phrase) :=
  q = both ∨ (q = jarsOfOil ∧ (p = some «admon» ∨ p = some «rabban-gamliel»))

theorem ambiguity (q : Phrase) :
    (includesJars (some «admon») q ∧ ¬ includesJars none q) ↔ q = jarsOfOil := by
  cases q <;> simp [includesJars]

theorem endorsement (q : Phrase) :
    (includesJars (some «rabban-gamliel») q ↔ includesJars (some «admon») q) ∧
    ((includesJars (some «rabban-gamliel») q ↔ includesJars none q) ↔ q ≠ jarsOfOil) := by
  cases q <;> simp [includesJars]

end Talmud.MixedClaims
