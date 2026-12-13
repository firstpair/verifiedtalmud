import VerifiedTalmud.Catalog

namespace Talmud.RecipientPreference
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:9:2–3.
MODELING: Model Yohanan’s explanation as consolidation of a divided gift between two intended priests. Begin with positive intended shares and permit transfer to one of them. No new recipient is introduced. -/

def transfer (p : Person) (a b x y : Nat) := p=«rabbi-yochanan-b-napacha» ∧ a>0 ∧ b>0 ∧ x=a+b ∧ y=0

theorem gain (a b x y : Nat) (h : transfer «rabbi-yochanan-b-napacha» a b x y) : x-a=b-y ∧ x>a := by
  unfold transfer at *
  grind

theorem splitGift (x : Nat) : (∃ a b, transfer «rabbi-yochanan-b-napacha» a b x 0) ↔ x≥2 := by
  constructor
  · unfold transfer; grind
  · intro h; exact ⟨1,x-1,by unfold transfer; grind⟩

end Talmud.RecipientPreference
