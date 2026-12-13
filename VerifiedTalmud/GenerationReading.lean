import VerifiedTalmud.Catalog

namespace Talmud.GenerationReading
open Catalog

/- SOURCE: Yevamot 78a:11–14.
MODELING: Separate the contradictory transmissions of Yohanan. Extend each parent-based rule to symbolic generation numbers only to compare them. Leave Minyamin’s variant readings unresolved. -/

def child (reporter p : Person) (father mother n : Nat) :=
 p=«rabbi-yochanan-b-napacha» ∧ ((reporter=«rabbah-bar-bar-chanah» ∧ n=father+1) ∨ (reporter=«rav-dimi» ∧ n=mother+1))

theorem equal (f m a b : Nat) (h : child «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» f m a) (k : child «rav-dimi» «rabbi-yochanan-b-napacha» f m b) : a=b ↔ f=m := by
  have ne : «rabbah-bar-bar-chanah» ≠ «rav-dimi» := by decide
  unfold child at *; grind

theorem exampleCase (a b : Nat) (h : child «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» 2 1 a) (k : child «rav-dimi» «rabbi-yochanan-b-napacha» 2 1 b) : a=3 ∧ b=2 := by
  have ne : «rabbah-bar-bar-chanah» ≠ «rav-dimi» := by decide
  unfold child at *; grind

end Talmud.GenerationReading
