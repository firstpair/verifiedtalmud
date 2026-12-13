import VerifiedTalmud.Catalog
/-! 107b:17–19. Two travelers with separate portions of meat and cheese at one table. Specialize Shmuel’s reading to this case. A change of origin alone cannot establish acquaintance or its absence. -/
namespace Talmud.InnTable
open Catalog

def permits (speaker : Person) (known : Prop) (_north _south : Bool) :=
  speaker = «shmuel-(amora)» ∧ ¬known
theorem unchanged (a b c d : Bool) (k : Prop) : permits «shmuel-(amora)» k a b ↔ permits «shmuel-(amora)» k c d := Iff.rfl
theorem originsInsufficient : permits «shmuel-(amora)» False true true ∧ ¬permits «shmuel-(amora)» True true true := by
  simp [permits]
theorem separate (k : Prop) (h : permits «shmuel-(amora)» k true true) (friends : k) : False :=
  h.2 friends

end Talmud.InnTable
