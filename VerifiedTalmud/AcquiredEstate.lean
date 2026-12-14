import VerifiedTalmud.Catalog

namespace Talmud.AcquiredEstate
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:7:1–2.
MODELING: Compare the inheritance exception with the purchase answer. Treat purchase as constructive possession for the proposed exchange. No rule about acquisition generally. -/

def classification (purchase : Prop) (entered : Prop) := purchase → entered

def exception (entered : Prop) (permitted : Prop) := permitted ↔ ¬entered

theorem noPurchaseException (purchase : Prop) (entered : Prop) (permitted : Prop) : classification purchase entered → exception entered permitted → purchase → ¬permitted := by
  unfold classification exception at *
  grind

theorem inheritanceAloneInsufficient (purchase : Prop) (entered : Prop) (permitted : Prop) : ¬purchase → exception entered permitted → (entered ↔ ¬permitted) := by
  unfold exception at *
  grind

end Talmud.AcquiredEstate
