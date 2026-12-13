import VerifiedTalmud.Catalog

namespace Talmud.AdarNotice
open Catalog

/- SOURCE: Megillah 30a:10–12.
MODELING: When Adar begins Friday, the later reading is day two and the preceding Sabbath is seven days earlier. Measure notice in elapsed days, with opening no earlier than day fifteen. -/

def notice (p : Person) (delay : Nat) := if p=rav then 20+delay else 13+delay

theorem edge (n : Nat) : notice «shmuel-(amora)» n<14 ↔ n=0 := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  simp [notice,h]; omega

theorem sunday : notice «shmuel-(amora)» 2=15 ∧ notice rav 2=22 := by
  decide

end Talmud.AdarNotice
