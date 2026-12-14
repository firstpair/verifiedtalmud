import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65a:10. The first flag marks lost teeth, the second a lack of bread. Rav Ḥinnana bar Shelamya in the name of Rav: his food diminishes with them. Amos 4:6 sets “cleanness of teeth” beside “want of bread”: the two go together, and neither comes without the other. -/
namespace Talmud.ToothlessAndBreadless
open Catalog

def words : List String := ["אמר", "רב", "חיננא", "בר", "שלמיא", "משמיה", "דרב", "כיון", "שנתקו", "שניו", "של", "אדם", "נתמעטו", "מזונותיו", "שנאמר", "(עמוס", "ד", ")", "גם", "(אנכי", "נתתי", "לך)", "נקיון", "שנים", "בכל", "עריכם", "וחוסר", "לחם", "בכל", "מקומותיכם"]

abbrev pairedCurse (cleanTeeth lackBread : Bool) := cleanTeeth == lackBread

def inPassage (p : Person) : Bool :=
  if p = «rav-hinnana-b-shelamya» then decide ((words.drop 1).take 4 = ["רב", "חיננא", "בר", "שלמיא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-hinnana-b-shelamya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["כיון", "שנתקו", "שניו", "של", "אדם", "נתמעטו", "מזונותיו"]) ∧
    (pairedCurse true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rav-hinnana-b-shelamya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 4 = ["נקיון", "שנים", "בכל", "עריכם"]) ∧
    (pairedCurse t l = true ↔ t = l) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.ToothlessAndBreadless
