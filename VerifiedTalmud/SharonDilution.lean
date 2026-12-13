import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 77a:1-3. Abaye cites the Sharon color comparison. Rava distinguishes weak wine or the purpose of dilution.
MODEL: Compare exact two-to-one and three-to-one recipes as integer volumes. These represent cited examples, not a general dispute about all wines.
-/
namespace Talmud.SharonDilution
open Catalog

def cup (v : Person) (wine total : Nat) :=
  total=wine+(if v=«abaye» then 2*wine else 3*wine)

theorem sharedCup (a r t : Nat) (x : cup «abaye» a t) (y : cup «rava» r t) :
    ∃ k, a=4*k ∧ r=3*k ∧ t=12*k := by
  simp [cup,«abaye»,«rava»] at *; exact ⟨t/12, by omega⟩

theorem waterDifference (a r t : Nat) (x : cup «abaye» a t) (y : cup «rava» r t) (p : 0<t) :
    t-a<t-r ∧ (t-r)-(t-a)=t/12 := by
  simp [cup,«abaye»,«rava»] at *; omega

end Talmud.SharonDilution
