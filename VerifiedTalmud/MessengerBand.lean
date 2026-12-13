import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 21a:3. Yoḥanan requires two days even with Nisan news where Tishrei messengers cannot reach.
MODEL: Model each route with a common travel measure and two reach limits. Test only the extra decree.
-/
namespace Talmud.MessengerBand
open Catalog

def special (v : Person) (n t d : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ d≤n ∧ ¬d≤t

def reported (a b : Person) (n t d days : Nat) :=
  a=«rebbi-ayvu-b-naggari» ∧ b=«rabbi-chiyya-b-abba» ∧ d≤n ∧ t<d ∧ days=1

theorem nonempty (n t : Nat) :
    (∃ d, special «rabbi-yochanan-b-napacha» n t d) ↔ t<n := by
  constructor
  · rintro ⟨d,h⟩; simp [special] at h; omega
  · intro h; exact ⟨n,by simp [special,h]⟩

theorem recover (n t d days : Nat) (h : reported «rebbi-ayvu-b-naggari» «rabbi-chiyya-b-abba» n t d days) :
    special «rabbi-yochanan-b-napacha» n t d ∧ days+1=2 ∧ t+1≤n := by
  simp [reported,special] at *; omega

end Talmud.MessengerBand
