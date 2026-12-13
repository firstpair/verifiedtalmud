import VerifiedTalmud.Catalog

namespace Talmud.MosesAndCreditedPerformance
open Catalog

/- SOURCE: Sotah 14a:7–8.
MODELING: In Simlai's reading, Land-dependent acts require entry. The promise to Moses is modeled as credit even without performance. Do not identify credit with the act. -/

def requirement (enters : Prop) (performs : Prop) := performs → enters

def promise (p : Person) (credited : Prop) := p=«moses» ∧ credited

theorem nonentryCase (enters : Prop) (performs : Prop) (credited : Prop) : ¬enters → requirement enters performs → promise «moses» credited → credited ∧ ¬performs := by
  unfold requirement promise at *
  grind

theorem conflationTest (enters : Prop) (performs : Prop) (credited : Prop) : requirement enters performs → promise «moses» credited → (credited → performs) → enters := by
  unfold requirement promise at *
  grind

end Talmud.MosesAndCreditedPerformance
