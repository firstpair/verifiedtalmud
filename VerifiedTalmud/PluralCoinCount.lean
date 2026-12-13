import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 25a:11-13. Yoḥanan permits proclamation even for one king’s coins. Ravina distinguishes the default plural from a larger identifying count.
MODEL: Compare exact count with the minimum two disclosed by plural wording. Hold other identifying conditions fixed. Leave the numbered identity of Ravina open.
-/
namespace Talmud.PluralCoinCount
open Catalog

def informative (v : Person) (n : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ n≥2 ∧ n≠2

theorem smallest (n : Nat) :
    informative «rabbi-yochanan-b-napacha» (n+1) ∧ ¬informative «rabbi-yochanan-b-napacha» n ↔ n=2 := by
  simp [informative]; omega

theorem ambiguity (n : Nat) :
    (∃ a b, a+b=n ∧ informative «rabbi-yochanan-b-napacha» a ∧ informative «rabbi-yochanan-b-napacha» b) ↔ 6≤n := by
  constructor
  · rintro ⟨a,b,k,h,l⟩; unfold informative at *; omega
  · intro k; exact ⟨3,n-3,by simp [informative]; omega⟩

end Talmud.PluralCoinCount
