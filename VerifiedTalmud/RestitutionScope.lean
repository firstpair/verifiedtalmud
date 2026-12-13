import VerifiedTalmud.Catalog

namespace Talmud.RestitutionScope
open Catalog

/- SOURCE: Bava Kamma 98b:8–9.
MODELING: Hisda’s proposed general disagreement versus Rabba’s challenge from the expected leaven parallel. Absence denotes a distinct dispute over proceedings in absentia. -/

def broad (p : Person) (dispute : Prop) := p=«rav-chisda» ∧ dispute

def objection (p : Person) (dispute : Prop) (leaven : Prop) := p=«rabbah-b-nachmani» ∧ (dispute → leaven)

def alternative (dispute : Prop) (absence : Prop) := ¬dispute ∧ absence

theorem expectedParallel (dispute : Prop) (leaven : Prop) : broad «rav-chisda» dispute → objection «rabbah-b-nachmani» dispute leaven → leaven := by
  unfold broad objection at *
  grind

theorem narrowExplanation (dispute : Prop) (leaven : Prop) (absence : Prop) : objection «rabbah-b-nachmani» dispute leaven → ¬leaven → absence → alternative dispute absence ∧ ¬broad «rav-chisda» dispute := by
  unfold broad objection alternative at *
  grind

end Talmud.RestitutionScope
