import VerifiedTalmud.Catalog
/-! 70a:19. The comparison joins two subjects of the same verb. The accompanying relative is Ham’s son in one verse and Shechem’s father in the other. The second explanation appeals to the repeated verb. The two family references stay distinct, and the other explanation appeals to the fourth position. -/
namespace Talmud.HamAndShechemReadings
open Catalog

def words : List String := ["מאן", "דאמר", "סרסו", "מתוך", "שקלקלו", "ברביעי", "קללו", "ברביעי", "ומאן", "דאמר", "רבעו", "גמר", "וירא", "וירא", "כתיב", "הכא", "וירא", "חם", "אבי", "כנען", "את", "ערות", "אביו", "וכתיב", "התם", "(בראשית", "לד,", "ב)", "וירא", "אותה", "שכם", "בן", "חמור", "וגו'"]

def subjectOf (p : Person) : Option Person := if p = «ham» then some «canaan» else if p = «shechem» then some «hamor» else none

def inPassage (p : Person) : Bool :=
  if p = «ham» then decide ((words.drop 17).take 1 = ["חם"]) else
  if p = «canaan» then decide ((words.drop 19).take 1 = ["כנען"]) else
  if p = «shechem» then decide ((words.drop 30).take 1 = ["שכם"]) else
  if p = «hamor» then decide ((words.drop 32).take 1 = ["חמור"]) else
  false

theorem textualCase  :
    (inPassage «ham» = true ∧
     inPassage «canaan» = true ∧
     inPassage «shechem» = true ∧
     inPassage «hamor» = true ∧
     (words.drop 16).take 4 = ["וירא", "חם", "אבי", "כנען"] ∧
     (words.drop 28).take 5 = ["וירא", "אותה", "שכם", "בן", "חמור"]) ∧
    (subjectOf «ham» = some «canaan» ∧ subjectOf «shechem» = some «hamor») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ham» = true ∧
     inPassage «canaan» = true ∧
     inPassage «shechem» = true ∧
     inPassage «hamor» = true ∧
     (words.drop 11).take 3 = ["גמר", "וירא", "וירא"] ∧
     (words.drop 5).take 3 = ["ברביעי", "קללו", "ברביעי"]) ∧
    (subjectOf «ham» ≠ subjectOf «shechem» ∧ «canaan» ≠ «hamor») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HamAndShechemReadings
