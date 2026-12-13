import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 9a:10-11. Sama objects that if Pappa fails to respond, others will not respond either. He limits the exclusion to a large gift.
MODEL: Model the objection as a conditional about one leading collector and a combined amount from others.
-/
namespace Talmud.CollectorSignal
open Catalog

def signal (v : Person) (own others : Nat) :=
  v=«rav-pappa» ∧ (own=0 → others=0)

theorem necessary (a b : Nat) (h : signal «rav-pappa» a b) :
    0<a+b ↔ 0<a := by
  simp [signal] at h; omega

theorem modest (cap : Nat) :
    (∃ a b, signal «rav-pappa» a b ∧ 0<a+b ∧ a<cap) ↔ 1<cap := by
  constructor
  · rintro ⟨a,b,h,p,k⟩; rw [necessary a b h] at p; omega
  · intro h; exact ⟨1,0,by simp [signal],by decide,h⟩

end Talmud.CollectorSignal
