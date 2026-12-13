import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 4:1:6. Phineas son of Hanina challenges a cause that would also cover other storage. Compare 4:1:7–8 on headroom and decay.
MODEL: A general explanation must predict both the positive and negative instances if those instances are assumed. Use independent conditional tests for the other two cases.
-/
namespace Talmud.InsulationObjections
open Catalog

def ratsAlone (v : Person) (produce other : Prop) :=
  v = «rebbi-phineas-b-rebbi-hanina» ∧ (produce → other)

theorem overbroad (general : Prop) (h : ratsAlone «rebbi-phineas-b-rebbi-hanina» True general) :
    ¬ general → False := by
  exact fun no => no (h.2 trivial)

theorem missingPremise :
    ∃ other, ratsAlone «rebbi-phineas-b-rebbi-hanina» True other := by
  exact ⟨True,rfl,fun _ => trivial⟩

def headroom (v : Person) (volume capacity : Nat) :=
  v = «rebbi-johanan-b-shila» ∧ volume < capacity

theorem capacity (v cap : Nat) : headroom «rebbi-johanan-b-shila» v cap ↔
    ∃ spill, 0 < spill ∧ v + spill ≤ cap := by
  simp only [headroom,eq_self,true_and]
  constructor
  · exact fun h => ⟨1,by omega⟩
  · rintro ⟨n,h⟩
    omega

def allowed (v : Person) (listed decayed : Prop) :=
  v = «rebbi-jeremiah-b-hanina» ∧ listed ∧ ¬ decayed

theorem qualifying (l d : Prop) :
    (l ∧ ¬ allowed «rebbi-jeremiah-b-hanina» l d) ↔ l ∧ d := by
  simp [allowed]
  grind

end Talmud.InsulationObjections
