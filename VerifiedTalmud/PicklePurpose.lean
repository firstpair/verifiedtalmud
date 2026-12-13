import VerifiedTalmud.Catalog

namespace Talmud.PicklePurpose
open Catalog

/- SOURCE: Shabbat 145a:7.
MODELING: Rav's distinction concerning pickles. Model the two single purposes as exhaustive and separate initial permission from liability. -/

def report (p : Person) (forFood : Prop) (forLiquid : Prop) (permitted : Prop) (liable : Prop) := p=rav ∧ ¬(forFood ↔ forLiquid) ∧ (forFood → permitted) ∧ (forLiquid → ¬permitted ∧ ¬liable)

theorem inferringThePurpose (forFood : Prop) (forLiquid : Prop) (permitted : Prop) (liable : Prop) : report rav forFood forLiquid permitted liable → (¬permitted ↔ forLiquid) := by
  unfold report at *
  grind

theorem exemptionWithoutPermission (forFood : Prop) (forLiquid : Prop) (permitted : Prop) (liable : Prop) : report rav forFood forLiquid permitted liable → ¬permitted → ¬liable ∧ report rav True False True False ∧ report rav False True False False := by
  unfold report at *
  grind

end Talmud.PicklePurpose
