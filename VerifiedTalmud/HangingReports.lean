import VerifiedTalmud.Catalog
/-! 24a:18–21. Separate the two proposed explanations of Rabbi Ḥanina’s observation of Rabbi. -/
namespace Talmud.HangingReports
open Catalog

inductive How where | straps | box | pouch deriving DecidableEq
def explains (witness subject : Person) (second : Bool) (a : How) :=
  witness = «rabbi-chanina-b-chama» ∧ subject = «rabi» ∧ a = (if second then .pouch else .box)
theorem eitherWay (a : How) :
    (∃ r, explains «rabbi-chanina-b-chama» «rabi» r a) ↔ a ≠ .straps := by
  cases a <;> simp [explains,Bool.exists_bool]
theorem unique (a : How) (u v : Bool)
    (h : explains «rabbi-chanina-b-chama» «rabi» u a) (k : explains «rabbi-chanina-b-chama» «rabi» v a) : u = v := by
  cases u <;> cases v <;> simp_all [explains]

end Talmud.HangingReports
