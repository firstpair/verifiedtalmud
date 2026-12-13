import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Peah 5:1:1,7. MODELING Compare four kav per beit kor of land with four per kor of yield, using whole units. Preserve Abbahu’s clarification to Zeira. -/
namespace Talmud.FieldOrYield
open Catalog

def amount (answer : Person) (area qty : Nat) := answer = «rabbi-abahu» ∧ qty = 4*area
def query (questioner : Person) (area crop qty : Nat) :=
  questioner = «rav-zera» ∧ (qty = 4*area ∨ qty = 4*crop)
theorem coincide (a c n : Nat) (h : amount «rabbi-abahu» a n) :
    n = 4*c ↔ a = c := by unfold amount at h; omega
theorem unique (a c : Nat) :
    (∀ m n, query «rav-zera» a c m → query «rav-zera» a c n → m = n) ↔ a = c := by
  constructor
  · intro h
    have e := h (4*a) (4*c) ⟨rfl,Or.inl rfl⟩ ⟨rfl,Or.inr rfl⟩
    omega
  · rintro rfl m n ⟨_,u⟩ ⟨_,v⟩
    omega
theorem shortfall (a c n : Nat) (h : amount «rabbi-abahu» a n) (k : a > c) : n ≥ 4*c + 4 := by
  unfold amount at h
  omega

end Talmud.FieldOrYield
