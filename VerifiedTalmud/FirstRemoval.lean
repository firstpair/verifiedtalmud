import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 4b:9-10. Abaye reconciles seven leaven-free days with removal on the first day by including the fourteenth of Nisan.
MODEL: Index the seven complete days from the fifteenth and assume leaven remains through the day of removal. Test day ordering only, not the hour.
-/
namespace Talmud.FirstRemoval
open Catalog

def test (v : Person) (removeDay : Nat) := v=«abaye» ∧ ∀ day : Nat, 15≤day → day<22 → removeDay<day

theorem lastDay (r : Nat) :
    test «abaye» r ↔ r≤14 := by
  constructor
  · intro h; have p:=h.2 15 (by decide) (by decide); omega
  · intro h; exact ⟨rfl,fun d k _ => by omega⟩

theorem unique (r : Nat) :
    (test «abaye» r ∧ ¬test «abaye» (r+1)) ↔ r=14 := by
  rw [lastDay,lastDay]; omega

end Talmud.FirstRemoval
