import VerifiedTalmud.Catalog

namespace Talmud.MaternalGrouping
open Catalog

/- SOURCE: Chullin 79a:2.
MODELING: Compare three cases limited to maternal horse versus donkey classifications under Rabbi Yehuda. Do not infer Shmuel's full ruling from the cited opinion. -/

def same (p : Person) (firstHorse : Prop) (secondHorse : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (firstHorse ↔ secondHorse)

theorem transitiveGrouping (firstHorse : Prop) (secondHorse : Prop) (thirdHorse : Prop) : same «rabbi-yehudah-b-ilai» firstHorse secondHorse → same «rabbi-yehudah-b-ilai» secondHorse thirdHorse → same «rabbi-yehudah-b-ilai» firstHorse thirdHorse := by
  unfold same at *
  grind

theorem twoMaternalTypes (firstHorse : Prop) (secondHorse : Prop) (thirdHorse : Prop) : ¬same «rabbi-yehudah-b-ilai» firstHorse secondHorse → ¬same «rabbi-yehudah-b-ilai» secondHorse thirdHorse → same «rabbi-yehudah-b-ilai» firstHorse thirdHorse := by
  unfold same at *
  grind

end Talmud.MaternalGrouping
