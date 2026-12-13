import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 38a:6. Rabba bar bar Ḥana transmits Yoḥanan's exception for unusually rapid spoilage. The contrast with Naḥman bar Yitzḥak follows in :7.
MODEL: Integer losses measured over a common interval. Isolate the threshold for compulsory sale on the exception, not the whole dispute.
-/
namespace Talmud.SpoilageConsensus
open Catalog

def exception (v : Person) (normal loss : Nat) :=
  (v=«rabbah-bar-bar-chanah» ∨ v=«rabbi-yochanan-b-napacha») ∧ normal < loss

theorem firstIncrease (n l : Nat) :
    (¬exception «rabbah-bar-bar-chanah» n l ∧
     exception «rabbi-yochanan-b-napacha» n (l+1)) ↔ n=l := by
  simp [exception]; omega

theorem combine (a b x y : Nat)
    (h : exception «rabbi-yochanan-b-napacha» (a+b) (x+y)) :
    exception «rabbi-yochanan-b-napacha» a x ∨ exception «rabbi-yochanan-b-napacha» b y := by
  simp [exception] at *; omega

theorem masking (a b x y : Nat) (h : exception «rabbi-yochanan-b-napacha» a x) :
    ¬exception «rabbi-yochanan-b-napacha» (a+b) (x+y) ↔ y+(x-a)≤b := by
  simp [exception] at *; omega

end Talmud.SpoilageConsensus
