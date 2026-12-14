import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26a:14–15. Half: two such payments make the full ransom that Rabbi Tarfon requires. The first flag selects his explanation, on which the tanna argues from ordinary damages of trampling. Then nothing shows a ransom for trampling. -/
namespace Talmud.RansomLearnedFromTrampling
open Catalog

def paragraph14 : List String := ["כופר", "שלם", "בתם", "לרבי", "טרפון", "מנא", "ליה", "לאו", "משום", "דסבר", "ליה", "כרבי", "יוסי", "הגלילי", "דאמר", "תם", "משלם", "חצי", "כופר", "ברה\"ר", "ומייתי", "לה", "מק\"ו", "מרגל", "אלמא", "איכא", "כופר", "ברגל"]
def paragraph15 : List String := ["אמר", "רב", "שימי", "מנהרדעא", "תנא", "מניזקין", "דרגל", "מייתי", "לה"]

def words : List String := paragraph14 ++ paragraph15
abbrev showsRansomForFoot (shimi footRansomAssumed : Bool) := !shimi && footRansomAssumed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 3).take 2 = ["לרבי", "טרפון"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 11).take 3 = ["כרבי", "יוסי", "הגלילי"]) else
  if p = «rav-shimi-of-nehardea» then decide ((words.drop 29).take 3 = ["רב", "שימי", "מנהרדעא"]) else
  false

theorem textualCase (h f : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 15).take 4 = ["תם", "משלם", "חצי", "כופר"]) ∧
    (h + h = f → f - h = h ∧ h ≤ f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 32).take 5 = ["תנא", "מניזקין", "דרגל", "מייתי", "לה"]) ∧
    (showsRansomForFoot true r = false ∧ (showsRansomForFoot false r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RansomLearnedFromTrampling
