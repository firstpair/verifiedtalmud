import VerifiedTalmud.Catalog

namespace Talmud.ImmediateFast
open Catalog
set_option autoImplicit false

/- Monday is residue zero. Model the three scheduled days once the
   opening Monday is fixed, without choosing when the court must start. -/
def scheduled (p : Person) (start t : Nat) :=
  p = «rav» ∧ start%7 = 0 ∧ (t = start ∨ t = start+3 ∨ t = start+7)

theorem weekdays (m t : Nat) (hm : m%7 = 0) :
    scheduled «rav» m t ↔ m ≤ t ∧ t ≤ m+7 ∧ (t%7 = 0 ∨ t%7 = 3) := by
  simp [scheduled,hm]
  omega

theorem overlap (a b : Nat) (ha : a%7 = 0) (hb : b%7 = 0) (h : a < b) :
    (∃ d, scheduled «rav» a d ∧ scheduled «rav» b d) ↔ b = a+7 := by
  constructor
  · rintro ⟨d,h1,h2⟩
    unfold scheduled at h1 h2
    omega
  · rintro rfl
    exact ⟨a+7,⟨rfl,ha,.inr (.inr rfl)⟩,⟨rfl,hb,.inl rfl⟩⟩

theorem thursday (m : Nat) (h : m%7 = 0) :
    scheduled «rav» m (m+3) ∧ ¬scheduled «rav» (m+7) (m+3) := by
  simp [scheduled,h]

end Talmud.ImmediateFast
