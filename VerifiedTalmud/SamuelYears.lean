import VerifiedTalmud.Catalog

/-! Jerusalem Bikkurim 2:1:3–5, Berakhot 4:1:22, Taanit 4:1:6.
SOURCE: שמואל הנביא in the list but שאול הנביא at the head of §5,
then immediately שמואל in the explanation. Keep both literal readings.
MODELING: compare positions in the text. No inference that the two
historical people had different lifespans follows from these readings. -/
namespace Talmud.SamuelYears
open Catalog

inductive Place where | listEntry | repeatEntry | explanation | prayer | fast
  deriving DecidableEq
open Place

def subject : Place → Person
  | repeatEntry => «king-saul»
  | _ => «samuel-(prophet)»

theorem exception (p : Place) :
    subject p = «king-saul» ↔ p = repeatEntry := by
  cases p <;> decide

theorem alignment (p q : Place) :
    subject p = subject q ↔ (p = repeatEntry ↔ q = repeatEntry) := by
  cases p <;> cases q <;> decide

theorem conflict (indexAt : Nat → Person)
    (a : indexAt 52 = «samuel-(prophet)») (b : indexAt 52 = «king-saul») : False :=
  (by decide : «samuel-(prophet)» ≠ «king-saul») (a.symm.trans b)

-- Count edits of the *name tokens*, not editorial corrections to the text.
def cost (candidate : Person) :=
  (if candidate = subject listEntry then 0 else 1) +
  (if candidate = subject repeatEntry then 0 else 1) +
  (if candidate = subject explanation then 0 else 1)

theorem unique_one_change (p : Person) :
    cost p ≤ 1 ↔ p = «samuel-(prophet)» := by
  simp only [cost,subject]
  have h : «samuel-(prophet)» ≠ «king-saul» := by decide
  by_cases a : p = «samuel-(prophet)» <;> by_cases b : p = «king-saul» <;> simp [a,b] <;> grind

theorem no_priority (p : Person) :
    ((if p = subject listEntry then 0 else 1) + (if p = subject repeatEntry then 0 else 1) = 1)
      ↔ p = «samuel-(prophet)» ∨ p = «king-saul» := by
  simp only [subject]
  have h : «samuel-(prophet)» ≠ «king-saul» := by decide
  by_cases a : p = «samuel-(prophet)» <;> by_cases b : p = «king-saul» <;> simp [a,b] <;> grind

def span (teacher mother child : Person) (before after total : Nat) :=
  teacher = «rebbi-yose-b-rebbu-abun» ∧ mother = «hannah» ∧ child = «samuel-(prophet)» ∧
  before + after = total

theorem weaning (n : Nat) :
    span «rebbi-yose-b-rebbu-abun» «hannah» «samuel-(prophet)» n 50 52 ↔ n = 2 := by
  simp [span]

theorem fifty (n : Nat) :
    span «rebbi-yose-b-rebbu-abun» «hannah» «samuel-(prophet)» 2 n 52 ↔ n = 50 := by
  simp [span]
  omega

theorem ambiguity (n : Nat) :
    (∃ after, span «rebbi-yose-b-rebbu-abun» «hannah» «samuel-(prophet)» n after 52) ↔ n ≤ 52 := by
  simp only [span]
  constructor
  · rintro ⟨a,_,_,_,e⟩
    omega
  · intro h
    exact ⟨52-n,trivial,trivial,trivial,by omega⟩

theorem compatible_heading (p : Place) :
    (∃ n, span «rebbi-yose-b-rebbu-abun» «hannah» (subject p) n 50 52) ↔
       p ≠ repeatEntry := by
  cases p <;> simp [span,subject,show «king-saul» ≠ «samuel-(prophet)» by decide]
  all_goals exact ⟨2,rfl⟩

end Talmud.SamuelYears
