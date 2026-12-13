import VerifiedTalmud.Catalog

namespace Talmud.PrayerDiscovery
open Catalog

/- SOURCE: Berakhot 22b:17.
MODELING: Compare Rabba and Rava for the discovered impurity case. Treat rejection in Rava's reply as failure of the validity claimed by Rabba. Neither rule addresses faultless cases. -/

def first (p : Person) (fault : Prop) (prayed : Prop) (counts : Prop) := p=«rabbah-b-nachmani» ∧ (fault ∧ prayed → counts)

def reply (p : Person) (fault : Prop) (prayed : Prop) (counts : Prop) := p=rava ∧ (fault ∧ prayed → ¬counts)

theorem forceOfDiscovery (fault : Prop) (prayed : Prop) (counts : Prop) : ¬(first «rabbah-b-nachmani» fault prayed counts ↔ reply rava fault prayed counts) ↔ fault ∧ prayed := by
  unfold first reply at *
  grind

theorem jointCompatibility (fault : Prop) (prayed : Prop) (counts : Prop) : first «rabbah-b-nachmani» fault prayed counts → reply rava fault prayed counts → prayed → ¬fault := by
  unfold first reply at *
  grind

end Talmud.PrayerDiscovery
