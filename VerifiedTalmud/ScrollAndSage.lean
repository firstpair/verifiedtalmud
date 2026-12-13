import VerifiedTalmud.Catalog
/-! 22b:2–3. COUNT Rava describes the subtraction from forty. Judah retains the full count. -/
namespace Talmud.ScrollAndSage
open Catalog

def count (p : Person) := if p = «rabbi-yehudah-b-ilai» then 40 else if p = «rava» then 40-1 else 0

theorem gap : count «rabbi-yehudah-b-ilai» = count «rava» + 1 ∧ count «rava» % 3 = 0 ∧ count «rabbi-yehudah-b-ilai» % 3 = 1 := by decide

theorem closest (n : Nat) :
    (n < count «rabbi-yehudah-b-ilai» ∧ ∀ k, k < count «rabbi-yehudah-b-ilai» → k ≤ n) ↔ n = count «rava» := by
  change (n < 40 ∧ ∀ k, k < 40 → k ≤ n) ↔ n = 39
  constructor
  · rintro ⟨a,b⟩; have := b 39 (by decide); omega
  · rintro rfl; exact ⟨by decide,by intros; omega⟩

end Talmud.ScrollAndSage
