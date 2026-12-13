import VerifiedTalmud.Catalog

namespace Talmud.WidowSavings
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 11:1:2.
MODELING: Yohanan and Shmuel assign a widow’s finds to her. The passage extends that allocation to surplus maintenance, and preserves worn clothing for either woman. Use common units. -/

def kept (p : Person) (widow : Bool) (finds food clothes : Nat) := clothes + if (p=«rabbi-yochanan-b-napacha» ∨ p=«shmuel-(amora)») ∧ widow=true then finds+food else 0

theorem difference (f m c : Nat) : kept «rabbi-yochanan-b-napacha» true f m c-kept «shmuel-(amora)» false f m c=f+m := by
  simp [kept]

theorem equal (f m c : Nat) : kept «shmuel-(amora)» true f m c=kept «rabbi-yochanan-b-napacha» false f m c ↔ f=0 ∧ m=0 := by
  simp [kept]

end Talmud.WidowSavings
