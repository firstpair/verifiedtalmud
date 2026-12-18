import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 32b:17. Among the speakers who address the accused directly, excluding Rava leaves Abaye alone in the recorded pair. Rav Ashi proposes a public call for arguments in favor of the accused. Its proponent is distinct from both proponents of direct reassurance. -/
namespace Talmud.AbayeRavaAndAshisCourtAnnouncement
open Catalog

def words : List String := ["רב", "כהנא", "אמר", "מדבריכם", "נזדכה", "פלוני", "אביי", "ורבא", "דאמרי", "תרוייהו", "אמרי'", "ליה", "אי", "לא", "קטלת", "לא", "תדחל", "רב", "אשי", "אמר", "כל", "מי", "שיודע", "לו", "זכות", "יבא", "וילמד", "עליו"]

def reassures (p : Person) := p = «abaye» ∨ p = «rava»
def appeals (p : Person) := p = «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 7).take 1 = ["ורבא"]) else
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 0).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (p : Person) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["אביי", "ורבא", "דאמרי", "תרוייהו"] ∧
     (words.drop 12).take 5 = ["אי", "לא", "קטלת", "לא", "תדחל"]) ∧
    ((reassures p ∧ p ≠ «rava») ↔ p = «abaye»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  have h : «abaye» ≠ «rava» := by decide
  unfold reassures
  grind

theorem consequence (p q : Person) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 8 = ["כל", "מי", "שיודע", "לו", "זכות", "יבא", "וילמד", "עליו"]) ∧
    (appeals p → reassures q → p ≠ q)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold appeals reassures
  rintro rfl (rfl|rfl) <;> decide

end Talmud.AbayeRavaAndAshisCourtAnnouncement
