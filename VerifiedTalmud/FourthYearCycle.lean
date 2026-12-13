import VerifiedTalmud.Catalog
/-! 7:5:1–3. Two reports of the House of Shammai concerning the surcharge and removal for fourth-year fruit. Count ordinary and sabbatical harvests in a collection, assuming the dates of fourth-year harvests are known. No exemption from sanctity is inferred. -/
namespace Talmud.FourthYearCycle
open Catalog

def exempt (p : Person) (sabbatical : Bool) := decide (p = «rabban-shimon-b-gamliel-(ii)») || sabbatical
def total (p : Person) (years : List Bool) := (years.filter (exempt p)).length
theorem excess (l : List Bool) : total «rabi» l + l.count false = total «rabban-shimon-b-gamliel-(ii)» l := by
  unfold total exempt
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a <;> simp [show «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» by decide] at * <;> omega
theorem agreement (l : List Bool) : total «rabi» l = total «rabban-shimon-b-gamliel-(ii)» l ↔ false ∉ l := by
  rw [← excess]; simp [List.count_eq_zero]
theorem refine (l : List Bool) (k : Nat) :
    total «rabban-shimon-b-gamliel-(ii)» (l ++ List.replicate k false) - total «rabi» (l ++ List.replicate k false) =
    total «rabban-shimon-b-gamliel-(ii)» l - total «rabi» l + k := by
  rw [← excess,← excess l]
  simp [List.count_append]

end Talmud.FourthYearCycle
