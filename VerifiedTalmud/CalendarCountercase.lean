import VerifiedTalmud.Catalog

namespace Talmud.CalendarCountercase
open Catalog

/- SOURCE: Niddah 39b:7–10.
MODELING: Count observations on the first and fifth in Pappa's proposed pattern and the explicitly listed observations in the reply, excluding other dates. This is an interpretive dispute about ritual counting. -/

def pattern (p : Person) (first : Nat) (fifth : Nat) := p=«rav-pappa» ∧ first=2 ∧ fifth=3

def answer (p : Person) (first : Nat) (fifth : Nat) := p=«rav-huna-b-r-yehoshua» ∧ first=3 ∧ fifth=0

theorem repeatedDate (first : Nat) (fifth : Nat) : pattern «rav-pappa» first fifth ∨ answer «rav-huna-b-r-yehoshua» first fifth → max first fifth=3 ∧ min first fifth<3 := by
  unfold pattern answer at *
  grind

theorem informationInTheFirst (first : Nat) (fifth : Nat) : pattern «rav-pappa» first fifth ∨ answer «rav-huna-b-r-yehoshua» first fifth → (answer «rav-huna-b-r-yehoshua» first fifth ↔ fifth<first) := by
  unfold pattern answer at *
  grind

end Talmud.CalendarCountercase
