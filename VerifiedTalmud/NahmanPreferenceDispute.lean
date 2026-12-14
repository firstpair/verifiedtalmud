import VerifiedTalmud.Catalog
/-! 45a:9. Compare only the highest priority under the two rankings of dignity and comfort. They agree on an option if it preserves both values or neither. Between options preserving opposite values, the first is preferred exactly by the ranking that gives its preserved value priority. -/
namespace Talmud.NahmanPreferenceDispute
open Catalog

def words : List String := ["לימא", "דרב", "נחמן", "תנאי", "היא", "לא", "דכולי", "עלמא", "אית", "להו", "דרב", "נחמן", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "בזיוני", "דאיניש", "עדיפא", "ליה", "טפי", "מניחא", "דגופיה", "ומר", "סבר", "ניחא", "דגופיה", "עדיף", "מבזיוני:"]

abbrev firstValue (dignityFirst dignity comfort : Bool) := if dignityFirst then dignity else comfort

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 6 = ["דכולי", "עלמא", "אית", "להו", "דרב", "נחמן"] ∧
     (words.drop 15).take 9 = ["מר", "סבר", "בזיוני", "דאיניש", "עדיפא", "ליה", "טפי", "מניחא", "דגופיה"]) ∧
    (firstValue true d c = firstValue false d c ↔ d = c) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 6 = ["ומר", "סבר", "ניחא", "דגופיה", "עדיף", "מבזיוני:"]) ∧
    (firstValue p d (!d) = true ↔ p = d) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.NahmanPreferenceDispute
