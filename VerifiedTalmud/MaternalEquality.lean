import VerifiedTalmud.Catalog
/-! 111a:3. Zechariah ben Hakatzav’s reported position. The two-child model assumes equal shares and a wholly divisible estate. -/
namespace Talmud.MaternalEquality
open Catalog

def split (teacher : Person) (total son daughter : Nat) :=
  teacher = «rabbi-zechariah-b-hakatzav» ∧ son + daughter = total ∧ son ≤ daughter ∧ daughter ≤ son
theorem uniqueness (n a b : Nat) : split «rabbi-zechariah-b-hakatzav» n a b ↔ a = b ∧ n = 2*a := by simp [split]; omega
theorem possible (n : Nat) : (∃ a b, split «rabbi-zechariah-b-hakatzav» n a b) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨a,b,h⟩; rw [uniqueness] at h; omega
  · intro h; exact ⟨n/2,n/2,(uniqueness _ _ _).mpr ⟨rfl,by omega⟩⟩
def transmitters (p : Person) := if p = «rabbi-zechariah-b-hakatzav» then [«rabbi-yose-b-yehudah»,«rabbi-elazar-b-yose»] else []
theorem channel : «rabbi-yose-b-yehudah» ∈ transmitters «rabbi-zechariah-b-hakatzav» ∧ «rabbi-elazar-b-yose» ∈ transmitters «rabbi-zechariah-b-hakatzav» ∧ «rabbi-yose-b-yehudah» ≠ «rabbi-elazar-b-yose» := by decide

end Talmud.MaternalEquality
