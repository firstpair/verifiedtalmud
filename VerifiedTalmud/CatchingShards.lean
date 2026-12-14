import VerifiedTalmud.Catalog

namespace Talmud.CatchingShards
open Catalog

/- SOURCE: Shabbat 96a:1.
MODELING: Compare loss of utility by inward seepage for pottery with outward leakage for the catching shard in Mar Zutra’s rationale. Assume entry implies leakage. -/

def shard (p : Person) (leaks : Prop) := p=«mar-zutra-b-rav-nachman» ∧ leaks

def vessel (admits : Prop) := admits

theorem distinctThreshold (admits : Prop) (leaks : Prop) : (admits → leaks) → (¬(vessel admits ↔ shard «mar-zutra-b-rav-nachman» leaks) ↔ leaks ∧ ¬admits) := by
  unfold shard vessel at *
  grind

theorem nestedVessels (admits : Prop) (leaks : Prop) : (admits → leaks) → ¬shard «mar-zutra-b-rav-nachman» leaks → ¬vessel admits := by
  unfold shard vessel at *
  grind

end Talmud.CatchingShards
