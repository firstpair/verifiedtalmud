import VerifiedTalmud.Catalog

namespace Talmud.OpeningFestival
open Catalog

/- SOURCE: Menachot 65b:6–7.
MODELING: Joshua compares an identifiable approaching festival with an identifiable new month. Test whether the immediately preceding weekday distinguishes the festival among candidates. Treat repeated weekly occurrences as separate candidates. -/

def unique (p : Person) (first : Nat) (later : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (first+later=1)

theorem criterion (first : Nat) (later : Nat) (h : first=1) : ¬unique «rabbi-yehoshua-b-hananyah» first later ↔ later>0 := by
  unfold unique at *
  grind

theorem consequence (first : Nat) (later : Nat) (h : first>0 ∧ later>0) : ¬unique «rabbi-yehoshua-b-hananyah» first later := by
  unfold unique at *
  grind

end Talmud.OpeningFestival
