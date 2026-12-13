import VerifiedTalmud.Catalog
/-! 11b:5. Three formulations of the concession attributed to Rabbi Yehuda. -/
namespace Talmud.ConsecratedPartThreshold
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "מודה", "רבי", "יהודה", "בדבר", "שעושה", "אותה", "טרפה", "רבא", "אמר", "בדבר", "שעושה", "אותה", "נבילה", "ורב", "ששת", "אמר", "בדבר", "שהיא", "מתה"]

def thresholds (p : Person) := if p = «rabbi-yehudah-b-ilai» then [(«rav-chisda»,words[9]!),(«rava»,words[15]!),(«rav-sheshet»,words[21]!)] else []
theorem reports : thresholds «rabbi-yehudah-b-ilai» = [(«rav-chisda»,"טרפה"),(«rava»,"נבילה"),(«rav-sheshet»,"מתה")] := by decide
theorem distinct : ((thresholds «rabbi-yehudah-b-ilai»).map Prod.fst).Nodup ∧ ((thresholds «rabbi-yehudah-b-ilai»).map Prod.snd).Nodup := by decide
theorem middle (p : Person) : (p,"נבילה") ∈ thresholds «rabbi-yehudah-b-ilai» ↔ p = «rava» := by rw [reports]; simp

end Talmud.ConsecratedPartThreshold
