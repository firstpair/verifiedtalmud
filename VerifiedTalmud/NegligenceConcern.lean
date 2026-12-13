import VerifiedTalmud.Catalog
/-! 8b:2. Locate the disagreement after the common analogy to immersions. -/
namespace Talmud.NegligenceConcern
open Catalog

def words : List String := ["אלא", "דכולי", "עלמא", "לטבילות", "מדמי", "להון", "ובחוששין", "לפשיעה", "קמיפלגי", "רבי", "יוחנן", "בן", "נורי", "סבר", "חיישינן", "לפשיעה", "ורבי", "עקיבא", "סבר", "לא", "חיישינן", "לפשיעה:"]

def stance (p : Person) := if p = «rabbi-yohanan-b-nuri» then (words.drop 14).take 2 else
  if p = «rabbi-akiva» then words.drop 19 else []
theorem contrast : (stance «rabbi-akiva»).take 2 = "לא" :: (stance «rabbi-yohanan-b-nuri»).take 1 ∧
    (stance «rabbi-yohanan-b-nuri»).head? = some "חיישינן" := by decide
theorem concern : (stance «rabbi-yohanan-b-nuri»).getLast? = some "לפשיעה" ∧
    (stance «rabbi-akiva»).getLast? = some "לפשיעה:" ∧ words[3]? = some "לטבילות" := by decide

end Talmud.NegligenceConcern
