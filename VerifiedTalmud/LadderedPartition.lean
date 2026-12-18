import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LadderedPartition
open Catalog

/- SOURCE: Eruvin 60a:4.
MODELING: Shmuel’s laddered wall retains partition status. Compare counting actual openings only with treating ladder width also as open space, assuming additive widths. -/

def actual (p : Person) (breach : Nat) := p=«shmuel-(amora)» ∧ breach≤10

def combined (ladders : Nat) (breach : Nat) := breach+ladders≤10

def attribution4 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כותל", "שרצפה", "בסולמות", "אפילו", "ביתר", "מעשר", "תורת", "מחיצה", "עליו"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem disputedWidth (ladders : Nat) (breach : Nat) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (actual «shmuel-(amora)» breach → (¬combined ladders breach ↔ 10-breach<ladders)) := by
  refine ⟨by decide, ?_⟩
  unfold actual combined at *
  grind

theorem fullyLined (ladders : Nat) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (10<ladders → actual «shmuel-(amora)» 0 ∧ ¬combined ladders 0) := by
  refine ⟨by decide, ?_⟩
  unfold actual combined at *
  grind

end Talmud.LadderedPartition
