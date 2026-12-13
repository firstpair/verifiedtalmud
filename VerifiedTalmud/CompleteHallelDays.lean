import VerifiedTalmud.Catalog
/-! 28b:6. ENUMERATION Sukkot with the assembly, Hanukkah, Passover and Weeks, in that order. -/
namespace Talmud.CompleteHallelDays
open Catalog

def calendar (p : Person) (abroad : Bool) : List Nat :=
  if p = «rabbi-shimon-b-yehotsadak» then if abroad then [9,8,2,2] else [8,8,1,1] else []

theorem increase :
    (calendar «rabbi-shimon-b-yehotsadak» true).sum = 21 ∧ (calendar «rabbi-shimon-b-yehotsadak» false).sum = 18 ∧
    List.zipWith Nat.sub (calendar «rabbi-shimon-b-yehotsadak» true) (calendar «rabbi-shimon-b-yehotsadak» false) = [1,0,1,1] := by decide

theorem location (a : Bool) : (calendar «rabbi-shimon-b-yehotsadak» a).sum > 18 ↔ a = true := by cases a <;> decide

end Talmud.CompleteHallelDays
