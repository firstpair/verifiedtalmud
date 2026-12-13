import VerifiedTalmud.Catalog

namespace Talmud.RansomOmission
open Catalog

/- SOURCE: Berakhot 62b:11.
MODELING: Project Rabbi Elazar's exposition about David onto a closed census with one ransom per counted person. Interpret failure to take ransom as zero payers in the described count. No demographic claim is intended. -/

def census (p : Person) (counted : Nat) (payers : Nat) (omitted : Nat) := p=«king-david» ∧ payers=0 ∧ payers+omitted=counted

theorem completeShortfall (counted : Nat) (payers : Nat) (omitted : Nat) : census «king-david» counted payers omitted → 0<counted → omitted=counted ∧ 0<omitted := by
  unfold census at *
  grind

theorem repairByPartialPayment (c : Nat) (paid missing add remn : Nat) : census «king-david» c paid missing → 0<add → add<c → paid+add+remn=c → 0<remn ∧ remn<missing := by
  unfold census at *
  grind

end Talmud.RansomOmission
