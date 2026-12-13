import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:9:2. Eleazar gives contrasting tables for Meir and Judah.
MODEL: Restrict to the notorious animal and the two stated events. Damage means harm to others, the other case is loss to a predator.
-/
namespace Talmud.TrusteeOutcomes
open Catalog

def charged (v : Person) (paid damage : Prop) :=
  if v=«rabbi-meir» then paid ∧ damage else paid ∨ damage

theorem split (p d : Prop) :
    (charged «rabbi-yehudah-b-ilai» p d ∧ ¬charged «rabbi-meir» p d) ↔
    ¬(p↔d) := by
  simp [charged,«rabbi-yehudah-b-ilai»,«rabbi-meir»]; grind

theorem refines (p d : Prop) :
    charged «rabbi-meir» p d → charged «rabbi-yehudah-b-ilai» p d := by
  simp [charged,«rabbi-yehudah-b-ilai»,«rabbi-meir»]; grind

theorem extremes (d : Prop) :
    charged «rabbi-yehudah-b-ilai» True d ∧ ¬ charged «rabbi-meir» False d := by
  simp [charged,«rabbi-yehudah-b-ilai»,«rabbi-meir»]

end Talmud.TrusteeOutcomes
