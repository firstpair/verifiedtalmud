import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 5:8:3. Yoḥanan cites two similar yet prohibited pairings from the house of Levi.
MODEL: These two cases alone test a classification that relies solely on resemblance.
-/
namespace Talmud.BirdComparison
open Catalog

def countercases (v : Person) (alike mixed : Nat → Prop) :=
  v=«rabbi-yochanan-b-napacha» ∧ alike 0 ∧ mixed 0 ∧ alike 1 ∧ mixed 1

theorem refuted (a m : Nat → Prop) (h : countercases «rabbi-yochanan-b-napacha» a m) :
    ¬(∀ i, a i → ¬m i) := by
  intro f; exact f 0 h.2.1 h.2.2.1

theorem robust (a m : Nat → Prop) (h : countercases «rabbi-yochanan-b-napacha» a m) (removed : Nat) :
    ∃ i, i≠removed ∧ a i ∧ m i := by
  by_cases e : removed=0
  · exact ⟨1,by omega,h.2.2.2⟩
  exact ⟨0,by omega,h.2.1,h.2.2.1⟩

end Talmud.BirdComparison
