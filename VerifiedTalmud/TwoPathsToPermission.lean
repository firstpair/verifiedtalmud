import VerifiedTalmud.Catalog

namespace Talmud.TwoPathsToPermission
open Catalog

/- SOURCE: Chullin 75a:15–16.
MODELING: Compare the two interpretations of the otherwise permissive opinion in the nine-month case. Track effective maternal and independent grounds only. Rava permits either ground in the explanation at issue. -/

def singleRoute (maternal : Prop) (permitted : Prop) := permitted ↔ maternal

def twoRoutes (p : Person) (maternal : Prop) (independent : Prop) (permitted : Prop) := p=rava ∧ (permitted ↔ maternal ∨ independent)

theorem countercase (maternal : Prop) (independent : Prop) (permitted : Prop) : twoRoutes rava maternal independent permitted → (¬singleRoute maternal permitted ↔ independent ∧ ¬maternal) := by
  unfold singleRoute twoRoutes at *
  grind

theorem independenceFromMaternalRoute (independent : Prop) : independent → twoRoutes rava True independent True ∧ twoRoutes rava False independent True ∧ ¬singleRoute False True := by
  unfold singleRoute twoRoutes at *
  grind

end Talmud.TwoPathsToPermission
