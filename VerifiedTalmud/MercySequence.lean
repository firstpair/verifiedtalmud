import VerifiedTalmud.Catalog
/-! 17b:2. SOURCE Huna on justice and kindness in Psalm 145. MODELING two ordered stages and a single changeover. -/
namespace Talmud.MercySequence
open Catalog

def resolves (speaker : Person) (first last turn : Nat) :=
  speaker = «rav-huna» ∧ first < turn ∧ turn ≤ last

theorem possible (a b : Nat) : (∃ t, resolves «rav-huna» a b t) ↔ a < b := by
  constructor
  · rintro ⟨t,_,i,j⟩
    omega
  · exact fun h => ⟨b,rfl,h,Nat.le_refl _⟩

theorem uniqueAdjacent (a t : Nat) : resolves «rav-huna» a (a+1) t ↔ t = a+1 := by
  simp [resolves]
  omega

end Talmud.MercySequence
