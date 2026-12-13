import VerifiedTalmud.Catalog

namespace Talmud.GoldWrit
open Catalog

/- SOURCE: Gittin 20b:2–5.
MODELING: Nahman answers Rava that explicit designation permits even the written material to count toward the settlement. Model credit capped at the debt, assuming realization of the material’s value. -/

def credit (p : Person) (said : Bool) (written blank debt : Nat) := if p=«rav-nachman-b-yaakov» ∧ said=true then min debt (written+blank) else 0

theorem full (w b d : Nat) (h : d≤w) : credit «rav-nachman-b-yaakov» true w b d=d := by
  simp [credit]; omega

theorem effect (w b d : Nat) : credit «rav-nachman-b-yaakov» false w b d<credit «rav-nachman-b-yaakov» true w b d ↔ 0<d ∧ 0<w+b := by
  simp [credit]; omega

end Talmud.GoldWrit
