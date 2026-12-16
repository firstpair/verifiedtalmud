import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:9. Indices zero through two represent black, white and green. The scope is the vessels under comparison. The preceding exchange identifies Ameimar. The proposed distinction by legal source is challenged. His answer turns on primary use with hot food or cold liquid. -/
namespace Talmud.GlazedVesselsAndTemperature
open Catalog

def words : List String := ["ומאי", "שנא", "לענין", "יין", "נסך", "דדריש", "מרימר", "מאני", "דקוניא", "בין", "אוכמא", "בין", "חיורי", "ובין", "ירוקי", "שרי", "וכי", "תימא", "יין", "נסך", "דרבנן", "חמץ", "דאורייתא", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון", "אמר", "ליה", "זה", "תשמישו", "על", "ידי", "חמין", "וזה", "תשמישו", "על", "ידי", "צונן"]

abbrev allowed774 (hot : Bool) (color : Nat) := color < 3 ∧ hot = false

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 6).take 1 = ["מרימר"]) else
  if p = «amemar» then decide ((words.drop 29).take 2 = ["אמר", "ליה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 5).take 11 = ["דדריש", "מרימר", "מאני", "דקוניא", "בין", "אוכמא", "בין", "חיורי", "ובין", "ירוקי", "שרי"]) ∧
    (n ≤ 2 → allowed774 false n) := by
  refine ⟨by decide, ?_⟩
  simp [allowed774] <;> omega

theorem consequence (n : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 29).take 12 = ["אמר", "ליה", "זה", "תשמישו", "על", "ידי", "חמין", "וזה", "תשמישו", "על", "ידי", "צונן"]) ∧
    (n < 3 → (allowed774 false n ∧ ¬ allowed774 true n)) := by
  refine ⟨by decide, ?_⟩
  simp [allowed774]

end Talmud.GlazedVesselsAndTemperature
