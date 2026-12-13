import VerifiedTalmud.Catalog

namespace Talmud.DistinctAccruals
open Catalog

/- SOURCE: Bava Kamma 117a:7–9.
MODELING: Use the final chronology in Jeremiah’s report. Record only the financial claim arising at acquisition and the separate later liability. No general rule about penalties is inferred. -/

def timing (p : Person) (lifting : Nat) (libation : Nat) (money : Nat) (other : Nat) := p=«rabbi-yirmeyah» ∧ money=lifting ∧ other=libation

theorem noSimultaneity (lifting : Nat) (libation : Nat) (money : Nat) (other : Nat) : timing «rabbi-yirmeyah» lifting libation money other → lifting<libation → money<other ∧ money≠other := by
  unfold timing at *
  grind

theorem delayPreserved (lifting : Nat) (libation money other delay : Nat) : timing «rabbi-yirmeyah» lifting libation money other → lifting≤libation → timing «rabbi-yirmeyah» lifting (libation+delay) money (other+delay) ∧ other+delay-money=other-money+delay := by
  unfold timing at *
  grind

end Talmud.DistinctAccruals
