import VerifiedTalmud.Catalog
/-! 13b:10. TRANSMISSION Compare the two reports of the eight prophetic books. A single scroll has no internal breaks between the eight books. The alternative has seven. -/
namespace Talmud.ScrollVersions
open Catalog

def consistent (report : Option Person) (breaks : Nat) :=
  (report = some «rabbi-yehudah-b-ilai» ∧ breaks = 0) ∨ (report = none ∧ breaks = 7)

theorem counts (p : Option Person) (n : Nat) (h : consistent p n) :
    (n+1 = 1 ↔ p = some «rabbi-yehudah-b-ilai») ∧ (n+1 = 8 ↔ p = none) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem incompatible (n : Nat) : ¬(consistent (some «rabbi-yehudah-b-ilai») n ∧ consistent none n) := by
  simp [consistent]; omega

theorem delta (a b : Nat) (h : consistent (some «rabbi-yehudah-b-ilai») a) (k : consistent none b) :
    (b+1)-(a+1) = 7 := by
  simp [consistent] at h k; omega

end Talmud.ScrollVersions
