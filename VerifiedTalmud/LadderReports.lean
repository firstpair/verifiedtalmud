import VerifiedTalmud.Catalog
/-! 9a:5–7. Model the location of the school dispute in two versions and the application of Rav’s extension of an appearance-based restriction. -/
namespace Talmud.LadderReports
open Catalog

def allowed (second privatePlace hillel : Bool) :=
  if second then privatePlace && hillel else privatePlace || hillel
def extendsBan (teacher : Person) (second hillel : Bool) :=
  teacher = «rav» ∧ (allowed second false hillel = false → allowed second true hillel = false)
theorem locus (v pr : Bool) : allowed v pr true ≠ allowed v pr false ↔ v = pr := by
  cases v <;> cases pr <;> decide
theorem adoption (h : Bool) : extendsBan «rav» true h ↔ h = false := by
  cases h <;> simp [extendsBan,allowed]
theorem objection : ¬ extendsBan «rav» false false ∧ extendsBan «rav» true false := by
  simp [extendsBan,allowed]

end Talmud.LadderReports
