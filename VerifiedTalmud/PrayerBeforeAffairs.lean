import VerifiedTalmud.Catalog

namespace Talmud.PrayerBeforeAffairs
open Catalog

/- SOURCE: Berakhot 14a:15–17.
MODELING: Keep the prohibition reported via Zeira distinct from the later promise for departure after prayer. Treat coincident ticks as unresolved by strict precedence, not as a recommendation. -/

def barred (p : Person) (prayer : Nat) (affairs : Nat) := p=«rav-zera» ∧ affairs<prayer

def promise (prayer : Nat) (departure : Nat) := prayer<departure

theorem separateTests (prayer : Nat) (affairs : Nat) (departure : Nat) : barred «rav-zera» prayer affairs → promise prayer departure → affairs<departure ∧ 2≤departure-affairs := by
  unfold barred promise at *
  grind

theorem roomForBoth (affairs : Nat) (departure : Nat) : (∃ t : Nat, barred «rav-zera» t affairs ∧ promise t departure) ↔ affairs+2≤departure := by
  unfold barred promise
  constructor
  · grind
  · intro h
    exact ⟨affairs+1,by grind⟩

end Talmud.PrayerBeforeAffairs
