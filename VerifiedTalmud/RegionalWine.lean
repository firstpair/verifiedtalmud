import VerifiedTalmud.Catalog

namespace Talmud.RegionalWine
open Catalog

/- SOURCE: Avodah Zarah 30a:16.
MODELING: Apply Rava’s locality qualification to the exposure discussion for sweet wine identified by Abbahu. Compare origins only, without applying the separate souring rule. -/

def applies (p : Person) (region origin : Nat) := p=rava ∧ region=origin

theorem unique (a b r : Nat) (h : a≠b) (k : applies rava r a) : ¬applies rava r b := by
  unfold applies at *
  grind

theorem swap (a b o : Nat) (h : a≠b) : ¬(applies rava a o ↔ applies rava b o) ↔ o=a ∨ o=b := by
  unfold applies at *
  grind

end Talmud.RegionalWine
