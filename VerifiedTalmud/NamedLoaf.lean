import VerifiedTalmud.Catalog
/-! 13b:15. DISTINCTION Two loaves or two arrangements. Separate disqualification from the further penalty concerning the one outside the intent. -/
namespace Talmud.NamedLoaf
open Catalog

inductive Status where | defective | piggul deriving DecidableEq
def status (p : Option Person) (chosen item : Bool) : Status :=
  if p = some «rabbi-yose-b-chalafta» ∧ item ≠ chosen then .defective else .piggul

theorem separation (c i : Bool) :
    status (some «rabbi-yose-b-chalafta») c i ≠ status none c i ↔ c ≠ i := by cases c <;> cases i <;> decide

theorem infer (a b i : Bool) :
    (status (some «rabbi-yose-b-chalafta») a i = status (some «rabbi-yose-b-chalafta») b i ↔ a = b) ∧
    status none a i = status none b i := by cases a <;> cases b <;> cases i <;> decide

end Talmud.NamedLoaf
