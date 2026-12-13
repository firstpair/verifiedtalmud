import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 80b:7-11. The original renter attribution is reversed in Rabbah bar Avuha’s version.
MODEL: Record paid-keeper status across the two versions. The first flag selects the alternative report. No determination of the artisan case.
-/
namespace Talmud.RenterAttributionFlip
open Catalog

def test (v : Person) (r p : Prop) := v=«rabbi-meir» ∧ (p ↔ r) ∨ v=«rabbi-yehudah-b-ilai» ∧ (p ↔ ¬r)

theorem criterion (r p : Prop) :
    test «rabbi-meir» r p ↔ test «rabbi-yehudah-b-ilai» (¬r) p := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (r p q : Prop) (h : test «rabbi-meir» r p) (k : test «rabbi-yehudah-b-ilai» r q) :
    (p ↔ ¬q) ∧ ¬test «rabbi-meir» (¬r) p := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.RenterAttributionFlip
