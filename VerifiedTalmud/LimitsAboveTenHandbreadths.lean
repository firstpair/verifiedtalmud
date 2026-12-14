import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:9–10. The flags mark travel more than ten handbreadths above the ground and travel over a post ten high and four wide. The question arises only above ten handbreadths and not over such a post; the passage leaves it open. Such a post counts as solid ground, so the Shabbat limit plainly applies on it. -/
namespace Talmud.LimitsAboveTenHandbreadths
open Catalog

def paragraph9 : List String := ["בעי", "רב", "חנניא", "יש", "תחומין", "למעלה", "מעשרה", "או", "אין", "תחומין", "למעלה", "מעשרה"]
def paragraph10 : List String := ["עמוד", "גבוה", "עשרה", "ורחב", "ארבעה", "לא", "תיבעי", "לך", "דארעא", "סמיכתא", "היא"]

def words : List String := paragraph9 ++ paragraph10
abbrev isDilemma (aboveTen solidPost : Bool) : Bool := aboveTen && !solidPost

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((words.drop 1).take 2 = ["רב", "חנניא"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 3).take 7 = ["יש", "תחומין", "למעלה", "מעשרה", "או", "אין", "תחומין"]) ∧
    (isDilemma a s = true ↔ a = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 12).take 8 = ["עמוד", "גבוה", "עשרה", "ורחב", "ארבעה", "לא", "תיבעי", "לך"]) ∧
    (isDilemma a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LimitsAboveTenHandbreadths
