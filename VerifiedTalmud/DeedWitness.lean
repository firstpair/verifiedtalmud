import VerifiedTalmud.Catalog

namespace Talmud.DeedWitness
open Catalog

/- SOURCE: Bava Batra 135b:7–9.
MODELING: Keep both deathbed deed traditions as alternatives. Encode the teacher-endorsement preference as Nahman bar Yitzhak’s additional criterion, not historical proof. -/

def account (speaker endorser : Person) := (speaker=«rabbi-yochanan-b-napacha» ∧ endorser=«rabbi-elazar-b-pedat») ∨ (speaker=«rabbi-elazar-b-pedat» ∧ endorser=«rabbi-yochanan-b-napacha»)
def preferred (reader endorser : Person) := reader=«rav-nahman-b-yitzhak» ∧ endorser=«rabbi-yochanan-b-napacha»

theorem select (s e : Person) (h : account s e) (k : preferred «rav-nahman-b-yitzhak» e) : s=«rabbi-elazar-b-pedat» := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold account preferred at *; grind

theorem pair : account «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» ∧ account «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» ∧ preferred «rav-nahman-b-yitzhak» «rabbi-yochanan-b-napacha» ∧ ¬preferred «rav-nahman-b-yitzhak» «rabbi-elazar-b-pedat» := by
  unfold account preferred; decide

end Talmud.DeedWitness
