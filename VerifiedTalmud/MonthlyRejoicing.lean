import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MonthlyRejoicing
open Catalog

/- SOURCE: Taanit 29a:18.
MODELING: Assume a common comparison level and ordered integer levels. Rav supplies directions, not equal changes. -/

def directions (p : Person) (av : Nat) (normal : Nat) (adar : Nat) := p=rav ∧ av<normal ∧ normal<adar

def attribution18 : List String := ["משנכנס", "אב", "ממעטין", "בשמחה", "כו'", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "כשם", "שמשנכנס", "אב", "ממעטין", "בשמחה", "כך", "משנכנס", "אדר", "מרבין", "בשמחה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((attribution18.drop 6).take 3 = ["רב", "יהודה", "בריה"]) else
  if p = «rabbi-shmuel-b-shilat» then decide ((attribution18.drop 9).take 4 = ["דרב", "שמואל", "בר", "שילת"]) else
  false

theorem separation (av : Nat) (normal : Nat) (adar : Nat) : (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     participant «rabbi-shmuel-b-shilat» = true) ∧
    (directions rav av normal adar → av+2≤adar) := by
  refine ⟨by decide, ?_⟩
  unfold directions at *
  grind

theorem balancedException (av : Nat) (normal : Nat) (adar : Nat) : (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     participant «rabbi-shmuel-b-shilat» = true) ∧
    (directions rav av normal adar → (normal-av=adar-normal ↔ av+adar=2*normal)) := by
  refine ⟨by decide, ?_⟩
  unfold directions at *
  grind

end Talmud.MonthlyRejoicing
