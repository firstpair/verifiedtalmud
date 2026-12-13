import VerifiedTalmud.Catalog

namespace Talmud.PrayerCalm
open Catalog
set_option autoImplicit false

def pray (p : Person) (u c : Prop) := p=«rav» ∧ (c → ¬u)

theorem anger (u c : Prop) (h : pray «rav» u c) (a : Prop) (x : a → u) (y : a) : ¬c ∧ ¬pray «rav» u True := by
  unfold pray at *
  grind

theorem converse (u : Prop) : (pray «rav» u True ∧ pray «rav» u False) ↔ ¬u := by
  unfold pray at *
  grind

end Talmud.PrayerCalm
