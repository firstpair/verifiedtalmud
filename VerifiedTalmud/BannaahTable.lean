import VerifiedTalmud.Catalog
/-! 57b:9. Measure both parts in a common whole unit. No rounding is assumed. -/
namespace Talmud.BannaahTable
open Catalog

def words : List String := ["שלחן", "של", "ת\"ח", "כיצד", "שני", "שלישי", "גדיל", "ושליש", "גלאי", "ועליו", "קערות", "וירק"]

def layout (asker teacher : Person) (cloth bare : Nat) :=
  asker = «rabbi-yochanan-b-napacha» ∧ teacher = «rabbi-bannaah» ∧ cloth = 2*bare
theorem total (c b : Nat) (h : layout «rabbi-yochanan-b-napacha» «rabbi-bannaah» c b) :
    c+b = 3*b ∧ 3*c = 2*(c+b) := by
  simp [layout] at h; omega
theorem attainable (n : Nat) :
    (∃ c b, layout «rabbi-yochanan-b-napacha» «rabbi-bannaah» c b ∧ c+b = n) ↔ n % 3 = 0 := by
  constructor
  · rintro ⟨c,b,h,rfl⟩; have := (total c b h).1; omega
  · intro h; exact ⟨2*(n/3),n/3,⟨rfl,rfl,rfl⟩,by omega⟩
theorem determined (a b c d : Nat) (x : layout «rabbi-yochanan-b-napacha» «rabbi-bannaah» a b) (y : layout «rabbi-yochanan-b-napacha» «rabbi-bannaah» c d)
    (h : a+b = c+d) : a = c ∧ b = d := by
  simp [layout] at *; omega

end Talmud.BannaahTable
