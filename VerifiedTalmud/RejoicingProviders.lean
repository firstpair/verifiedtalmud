import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 34b:4-5. Abaye assigns festival rejoicing to the husband. The response extends provision to the widow’s host.
MODEL: Model provision through either route in a household containing wives and widows. Individual direct obligation is a distinct question.
-/
namespace Talmud.RejoicingProviders
open Catalog

def test (v : Person) (wives widows husbands hosts : Nat) := v=«abaye» ∧ wives≤husbands ∧ widows≤hosts

theorem criterion (w u h s : Nat) (h' : w+u=h+s) :
    test «abaye» w u h s ↔ w=h ∧ u=s := by
  simp [test] at * <;> grind

theorem boundary (w u h s k : Nat) (a : test «abaye» w u h s) :
    test «abaye» w (u+k) h s ↔ k≤s-u := by
  simp [test] at * <;> grind

end Talmud.RejoicingProviders
