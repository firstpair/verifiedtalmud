import VerifiedTalmud.Catalog

namespace Talmud.DeferredAccounting
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 23:1:1.
MODELING: Compare settlement after Sabbath with settlement after the festival in the Jerusalem eve-of-Passover example. Use integer endpoints and hypothetical dates. -/

def deferredAccounting (sabbath : Nat) (festival : Nat) (settled : Nat) := sabbath<settled ∧ settled≤festival

theorem criterion (sabbath : Nat) (festival : Nat) (settled : Nat) (h : deferredAccounting sabbath festival settled) : sabbath<festival := by
  unfold deferredAccounting at *
  grind

theorem consequence (sabbath : Nat) (festival : Nat) : deferredAccounting sabbath festival (sabbath+1) ↔ sabbath<festival := by
  unfold deferredAccounting at *
  grind

end Talmud.DeferredAccounting
