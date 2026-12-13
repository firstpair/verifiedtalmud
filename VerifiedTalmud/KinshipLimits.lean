import VerifiedTalmud.Catalog

namespace Talmud.KinshipLimits
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:4:5.
MODELING: Compare Hanin’s express exception and Bar Kappara’s finite limit. Use an arbitrary last included generation in a line outside that exception. -/

def finite (p : Person) (depth : Nat) (limit : Nat) := p=«bar-kappara» ∧ depth≤limit

def unbounded (exception : Prop) := ¬exception

theorem beyondLimit (depth : Nat) (limit : Nat) (exception : Prop) : ¬exception → (unbounded exception ∧ ¬finite «bar-kappara» depth limit ↔ limit<depth) := by
  unfold finite unbounded at *
  grind

theorem firstSeparatingGeneration (depth : Nat) (limit : Nat) : finite «bar-kappara» depth limit ∧ ¬finite «bar-kappara» (depth+1) limit ↔ depth=limit := by
  unfold finite at *
  grind

end Talmud.KinshipLimits
