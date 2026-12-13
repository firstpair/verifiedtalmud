import VerifiedTalmud.Catalog
/-! 36a:14. Use true for ordinary food. Of a model requiring usability today alone and one requiring it on both sides of the change, only the first accepts the loaf in Rav Naḥman’s answer to Rava. Among the four assignments of today and tomorrow, this is the sole one separating the two proposed validity tests. The comparison is confined to these proposals. -/
namespace Talmud.RavaAndTheChangingStatusOfTheLoaf
open Catalog

def words : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "ככר", "זו", "היום", "חול", "ולמחר", "קדש", "ואמר", "עירבו", "לי", "בזה", "מהו", "א\"ל", "עירובו", "עירוב"]

def fit (today tomorrow : Bool) (atTransition : Bool) := if atTransition then today && tomorrow else today

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (strict : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["ככר", "זו", "היום", "חול", "ולמחר", "קדש"] ∧
     (words.drop 17).take 2 = ["עירובו", "עירוב"]) ∧
    (fit true false strict = true ↔ strict = false) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

theorem consequence (t n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 4 = ["היום", "חול", "ולמחר", "קדש"] ∧
     (words.drop 12).take 3 = ["עירבו", "לי", "בזה"]) ∧
    (fit t n false ≠ fit t n true ↔ t = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.RavaAndTheChangingStatusOfTheLoaf
