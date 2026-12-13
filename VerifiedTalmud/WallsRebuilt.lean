import VerifiedTalmud.Catalog
/-! 4a:1–4. Elazar reconciles attributions by distinguishing initial fortification, rebuilding after destruction and later repair. Times are ordinal positions, not dates. The text says walled since Joshua’s time, not that Joshua built every wall personally. -/
namespace Talmud.WallsRebuilt
open Catalog

def history (p q : Person) (origin ruin rebuilt damage repair : Nat) :=
  p = «joshua» ∧ q = «asa» ∧ origin < ruin ∧ ruin < rebuilt ∧ rebuilt < damage ∧ damage < repair
theorem spacing (o r b d a : Nat) (h : history «joshua» «asa» o r b d a) :
    o+2 ≤ b ∧ b+2 ≤ a := by have := h.2.2; omega
theorem distinct (o r b d a : Nat) (h : history «joshua» «asa» o r b d a) :
    [o,b,a].Nodup := by
  have := spacing _ _ _ _ _ h
  simp; omega
theorem possible (o a : Nat) : (∃ r b d, history «joshua» «asa» o r b d a) ↔ o+4 ≤ a := by
  constructor
  · rintro ⟨r,b,d,h⟩; have := spacing _ _ _ _ _ h; omega
  · intro h; exact ⟨o+1,o+2,o+3,by simp [history]; omega⟩

end Talmud.WallsRebuilt
