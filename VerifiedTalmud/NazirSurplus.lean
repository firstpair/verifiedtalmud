import VerifiedTalmud.Catalog

namespace Talmud.NazirSurplus
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 2:4:6.
MODELING: Model two proposed uses of leftover bread. The extra premise that every other nazir already brings the required bread is kept explicit. Distinguish bread from wine and from the separate tenth-ephah dispute. -/

def blocked (reader : Person) (alone : Prop) (lacks : Nat → Prop) :=
  reader = «rav-chisda» ∧ ¬ alone ∧ ∀ i, ¬ lacks i

theorem noUse (a : Prop) (l : Nat → Prop) :
    blocked «rav-chisda» a l ↔ ¬ (a ∨ ∃ i, l i) := by
  simp [blocked]

theorem oneOpening (i : Nat) :
    blocked «rav-chisda» False (fun _ => False) ∧
    ¬ blocked «rav-chisda» False (· = i) := by
  simp [blocked]

inductive Remainder where | bread | wine | tenth
def gifts (reader : Person) (x : Remainder) :=
  x = .wine ∨ (x = .tenth ∧ reader = «rabbi-elazar-b-pedat»)

theorem divergence (x : Remainder) :
    gifts «rabbi-elazar-b-pedat» x ∧ ¬ gifts «rabbi-yochanan-b-napacha» x ↔ x = .tenth := by
  have e : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  cases x <;> simp [gifts,e]

end Talmud.NazirSurplus
