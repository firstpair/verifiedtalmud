import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DyeCosts
open Catalog

/- SOURCE: Avodah Zarah 7a:1.
MODELING: Judah uses the lesser of expenditure and improvement for the dyer. Extend to equality where the two measures coincide. -/

def payment (p : Person) (cost gain : Nat) := if p=«rabbi-yehudah-b-ilai» then min cost gain else 0

def attribution1 : List String := ["ר\"מ", "אומר", "נותן", "לו", "דמי", "צמרו", "רבי", "יהודה", "אומר", "אם", "השבח", "יתר", "על", "היציאה", "נותן", "לו", "את", "היציאה", "ואם", "היציאה", "יתירה", "על", "השבח", "נותן", "לו", "את", "השבח"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution1.drop 0).take 1 = ["ר\"מ"]) else
  false

theorem shortfall (c v : Nat) : (participant «rabbi-meir» = true) ∧
    (c-payment «rabbi-yehudah-b-ilai» c v=c-v) := by
  refine ⟨by decide, ?_⟩
  simp [payment]; omega

theorem change (c v : Nat) : (participant «rabbi-meir» = true) ∧
    (payment «rabbi-yehudah-b-ilai» c (v+1)>payment «rabbi-yehudah-b-ilai» c v ↔ v<c) := by
  refine ⟨by decide, ?_⟩
  simp [payment]; omega

end Talmud.DyeCosts
