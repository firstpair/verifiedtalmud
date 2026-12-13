import VerifiedTalmud.Catalog

namespace Talmud.OutsideFault
open Catalog

/- SOURCE: Menachot 25a:4–5.
MODELING: Abaye excludes the outside fault from frontplate relief. Model the necessary presence condition and the incompatibility with departure, without sufficiency. -/

def outsideFault (p : Person) (outside : Prop) (present : Prop) (relieved : Prop) := p=abaye ∧ ((relieved → present) ∧ (outside → ¬present))

theorem criterion (outside : Prop) (present : Prop) (relieved : Prop) (h : outsideFault abaye outside present relieved) : ¬(outside ∧ relieved) := by
  unfold outsideFault at *
  grind

theorem consequence : outsideFault abaye False True False ∧ outsideFault abaye False True True := by
  unfold outsideFault at *
  grind

end Talmud.OutsideFault
