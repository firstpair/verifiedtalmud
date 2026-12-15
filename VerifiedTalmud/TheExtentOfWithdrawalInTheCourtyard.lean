import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:4–5. Assume the alternatives are exhaustive and that a rabbinic precaution would require withdrawal throughout the courtyard. Assume equal risk implies extending the restriction from the area near the altar to the entire courtyard, as Rav Aha bar Ahava proposes. -/
namespace Talmud.TheExtentOfWithdrawalInTheCourtyard
open Catalog

def paragraph4 : List String := ["אמר", "רב", "אחא", "בר", "אהבה", "שמע", "מינה", "מעלות", "דאורייתא", "והכי", "גמירי", "להו"]
def paragraph5 : List String := ["דאי", "ס\"ד", "דרבנן", "מאי", "שנא", "בין", "האולם", "ולמזבח", "דילמא", "מיקרו", "'", "ועיילי", "מכולה", "עזרה", "נמי", "נפרשו", "דילמא", "מיקרו", "ועיילי"]

def words : List String := paragraph4 ++ paragraph5
abbrev precaution (near whole : Prop) := near → whole

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-bar-ahava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "אהבה"]) else
  false

theorem textualCase (traditional rabbinic whole : Prop) (casesGiven : traditional ∨ rabbinic) (extendsAll : rabbinic → whole) (limited : ¬ whole) :
    (inPassage «rav-aha-bar-ahava» = true ∧
     (words.drop 5).take 7 = ["שמע", "מינה", "מעלות", "דאורייתא", "והכי", "גמירי", "להו"]) ∧
    (traditional) := by
  refine ⟨by decide, ?_⟩
  exact casesGiven.resolve_right (fun r => limited (extendsAll r))

theorem consequence (near whole : Prop) (localRule : near) (limited : ¬ whole) :
    (inPassage «rav-aha-bar-ahava» = true ∧
     (words.drop 24).take 7 = ["מכולה", "עזרה", "נמי", "נפרשו", "דילמא", "מיקרו", "ועיילי"]) ∧
    (¬ precaution near whole) := by
  refine ⟨by decide, ?_⟩
  exact fun h => limited (h localRule)

end Talmud.TheExtentOfWithdrawalInTheCourtyard
