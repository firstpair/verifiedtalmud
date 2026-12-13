import VerifiedTalmud.Catalog

namespace Talmud.TzipporiRectangle
open Catalog

/- SOURCE: Megillah 6a:9–11.
MODELING: For the reported rectangles assume four mil per parasang and twelve equal comparison shares. Area alone supplies no preference between terrain types. -/

def area (p : Person) (scale : Nat) := if p=«rabbi-shimon-b-lakish» then 16*16 else (22*scale)*(6*scale)

theorem margin : area «rabbi-shimon-b-lakish» 4 = area «rabbi-yochanan-b-napacha» 4 / 12 + 80 := by
  decide

theorem shares (n : Nat) : area «rabbi-shimon-b-lakish» 4 * n > area «rabbi-yochanan-b-napacha» 4 ↔ n ≥ 9 := by
  have a : area «rabbi-shimon-b-lakish» 4 = 256 := by decide
  have b : area «rabbi-yochanan-b-napacha» 4 = 2112 := by decide
  rw [a,b]; omega

end Talmud.TzipporiRectangle
