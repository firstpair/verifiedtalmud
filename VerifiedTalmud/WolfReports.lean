import VerifiedTalmud.Catalog

namespace Talmud.WolfReports
open Catalog
set_option autoImplicit false

def sight (speaker : Person) (seen unusual : Prop) :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ seen ∧ unusual

theorem two_readings (s u chase : Prop) :
    (sight «rebbi-yose-b-rebbu-abun» s u ↔ s ∧ chase) ↔
    (s → (u ↔ chase)) := by
  unfold sight
  grind

theorem independence :
    (∃ s u c : Prop, sight «rebbi-yose-b-rebbu-abun» s u ∧ ¬(s ∧ c)) ∧
    (∃ s u c : Prop, (s ∧ c) ∧ ¬sight «rebbi-yose-b-rebbu-abun» s u) := by
  exact ⟨⟨True,True,False,⟨rfl,trivial,trivial⟩,fun h => h.2⟩,
    ⟨True,False,True,⟨trivial,trivial⟩,fun h => h.2.2⟩⟩

end Talmud.WolfReports
