import VerifiedTalmud.Catalog
/-! 5a:3. Distinguish the five phrases interpreted by Resh Lakish and treat Prophets and Writings as one combined response to the fourth phrase. -/
namespace Talmud.SinaiReading
open Catalog

inductive Phrase where | tablets | teaching | command | written | instruct deriving DecidableEq
open Phrase
def part (p : Phrase) : Nat :=
  match p with
  | tablets => 1
  | teaching => 2
  | command => 3
  | written => 4
  | instruct => 5

def handed (teacher recipient : Person) (granted : Nat → Prop) :=
  teacher = «rabbi-shimon-b-lakish» ∧ recipient = «moses» ∧ ∀ p, granted (part p)

theorem complete (g : Nat → Prop) : handed «rabbi-shimon-b-lakish» «moses» g ↔ g 1 ∧ g 2 ∧ g 3 ∧ g 4 ∧ g 5 := by
  constructor
  · intro h
    exact ⟨h.2.2 tablets,h.2.2 teaching,h.2.2 command,h.2.2 written,h.2.2 instruct⟩
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨rfl,rfl,?_⟩
    intro p
    cases p <;> simp [part,a,b,c,d,e]

theorem lastNecessary (g : Nat → Prop) (absent : ¬ g 5) : ¬ handed «rabbi-shimon-b-lakish» «moses» g := by
  exact fun h => absent (h.2.2 instruct)

end Talmud.SinaiReading
