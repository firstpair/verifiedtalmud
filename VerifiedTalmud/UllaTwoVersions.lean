import VerifiedTalmud.Catalog
/-! 42b:2. The handover of the red heifer service to a non-priest. Use the verdicts in the source as data, preserving both versions of Ulla’s report. -/
namespace Talmud.UllaTwoVersions
open Catalog

def words : List String := ["איתמר", "שחיטת", "פרה", "בזר", "ר'", "אמי", "אמר", "כשרה", "ור'", "יצחק", "נפחא", "אמר", "פסולה", "עולא", "אמר", "כשרה", "ואמרי", "לה", "פסולה"]

def answer (p : Person) (later : Bool) :=
  if p = «rabbi-ammi» then words[7]? else if p = «rabbi-yitzhak-nappaha» then words[12]? else
  if p = «ulla» then words[if later then 18 else 15]? else none
theorem first (v : Bool) : answer «ulla» v = answer «rabbi-ammi» v ↔ v = false := by
  cases v <;> decide
theorem alternative (v : Bool) : answer «ulla» v = answer «rabbi-yitzhak-nappaha» v ↔ v = true := by
  cases v <;> decide
theorem fixed (v : Bool) : answer «rabbi-ammi» v = some "כשרה" ∧ answer «rabbi-yitzhak-nappaha» v = some "פסולה" := by
  cases v <;> decide

end Talmud.UllaTwoVersions
