import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93b:2. The question continues Rav Ashi’s example of Rabbi Eliezer’s test. Holding the other conditions fixed, the priest must be able to stand on the foot on the floor alone. Ravina adduces reception by the right hand. Mere aid does not replace the principal act. His personal name is explicit but the passage gives no patronymic to resolve the catalog namesakes. -/
namespace Talmud.AnAssistingHandInTheTemple
open Catalog

def words : List String := ["ואמאי", "הא", "קא", "מסייע", "בהדי", "הדדי", "לאו", "משום", "דאמרינן", "מסייע", "אין", "בו", "ממש", "אמר", "רבינא", "אף", "אנן", "נמי", "תנינא", "קיבל", "בימין", "ושמאל", "מסייעתו", "עבודתו", "כשרה", "ואמאי", "הא", "קא", "מסייע", "בהדי", "הדדי", "לאו", "משום", "דאמרינן", "מסייע", "אין", "בו", "ממש", "ש\"מ:"]

abbrev service864 (independent _help : Bool) := independent

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 14).take 1 = ["רבינא"]) else
  false

theorem textualCase (canStand : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 0).take 13 = ["ואמאי", "הא", "קא", "מסייע", "בהדי", "הדדי", "לאו", "משום", "דאמרינן", "מסייע", "אין", "בו", "ממש"]) ∧
    (service864 canStand true = true ↔ canStand = true) := by
  refine ⟨by decide, ?_⟩
  cases canStand <;> decide

theorem consequence (helped : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 13).take 12 = ["אמר", "רבינא", "אף", "אנן", "נמי", "תנינא", "קיבל", "בימין", "ושמאל", "מסייעתו", "עבודתו", "כשרה"]) ∧
    (service864 true helped = true ∧ service864 true helped ≠ service864 false true) := by
  refine ⟨by decide, ?_⟩
  cases helped <;> decide

end Talmud.AnAssistingHandInTheTemple
