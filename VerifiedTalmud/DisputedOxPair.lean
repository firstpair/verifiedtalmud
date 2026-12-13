import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 35b:3-5. Rabbi Ḥiyya bar Abba extends Sumakhos’s division to opposing certain claims. The Mishnah contrasts two allocations of unequal losses.
MODEL: Model the halfway award only for a disputed increment. Losses in whole units and awards in quarters. Ignore recovery caps.
-/
namespace Talmud.DisputedOxPair
open Catalog

def test (v : Person) (authority : Person) (large small due : Nat) := v=«rabbi-chiyya-b-abba» ∧ authority=«sumkhos» ∧ small≤large ∧ 2*due=(4*large+2*small)+(2*large+4*small)

theorem midpoint (l s d : Nat) (h : test «rabbi-chiyya-b-abba» «sumkhos» l s d) :
    d=3*(l+s) ∧ d-(2*l+4*s)=l-s := by
  simp [test,«sumkhos»,«rabbi-chiyya-b-abba»] at * <;> omega

theorem contrast (l s d : Nat) (h : test «rabbi-chiyya-b-abba» «sumkhos» l s d) :
    d=4*l+2*s ↔ l=s := by
  simp [test,«sumkhos»,«rabbi-chiyya-b-abba»] at * <;> omega

end Talmud.DisputedOxPair
