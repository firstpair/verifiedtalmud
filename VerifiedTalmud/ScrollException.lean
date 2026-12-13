import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 6b:7-9. Rabbi Yoḥanan counts all thirty-nine categories separately in one lapse. The Gemara relocates the hidden scroll’s exception to another liability.
MODEL: Separate counts for unwitting acts from the one disputed category in a different sanction. No legal application.
-/
namespace Talmud.ScrollException
open Catalog

def test (v : Person) (single joint exempt : Nat) := v=«rabbi-yochanan-b-napacha» ∧ single+joint=39 ∧ joint=0 ∧ exempt=1

theorem reductio (s j e : Nat) (h : test «rabbi-yochanan-b-napacha» s j e) :
    s≠1 ∧ s≠39-e := by
  simp [test] at * <;> omega

theorem candidates (s j e known candidates : Nat) (h : test «rabbi-yochanan-b-napacha» s j e) (k : candidates+known=s) (a : 1≤known) (b : e≤candidates) :
    1≤candidates ∧ candidates≤38 ∧ (candidates=1 ↔ known=38) := by
  simp [test] at * <;> omega

end Talmud.ScrollException
