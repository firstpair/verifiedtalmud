import VerifiedTalmud.Catalog
/-! 41a:1–5. Compare the identity of the writer of the undertaking in the two reconstructions. The person who initiated release changes between readings. The underlying legal explanations remain distinct. -/
namespace Talmud.WritRoles
open Catalog

inductive Actor where | first | second | freed deriving DecidableEq
open Actor
def writer (teacher interpretation : Option Person) : Actor :=
  if teacher = some «rabban-shimon-b-gamliel-(ii)» then
    if interpretation = some «ulla» then second else first
  else freed

theorem invariant (t : Option Person) :
    writer t none = writer t (some «ulla») ↔ t ≠ some «rabban-shimon-b-gamliel-(ii)» := by
  unfold writer
  split <;> simp_all

theorem difference (i : Option Person) :
    writer (some «rabban-shimon-b-gamliel-(ii)») i ≠ writer none i := by
  simp [writer]
  split <;> decide

theorem identify (i : Option Person) :
    writer (some «rabban-shimon-b-gamliel-(ii)») i = second ↔ i = some «ulla» := by
  simp [writer]

end Talmud.WritRoles
