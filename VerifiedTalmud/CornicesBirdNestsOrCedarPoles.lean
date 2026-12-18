import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3a:12–13. View 1 is that it means carved birds’ nests, as Rav Ḥama son of Rabba bar Avuh says; view 2 is the West’s, cedar poles. Whoever allows cedar poles allows nests all the more; whoever allows nests does not allow poles. -/
namespace Talmud.CornicesBirdNestsOrCedarPoles
open Catalog

def paragraph12 : List String := ["מאי", "אמלתרא", "רב", "חמא", "בריה", "דרבה", "בר", "אבוה", "אמר", "קיני", "כי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "פסקי", "דארזא"]
def paragraph13 : List String := ["מאן", "דאמר", "פסקי", "דארזא", "כ\"ש", "קיני", "מ\"ד", "קיני", "אבל", "פסקי", "דארזא", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev amalteraCounts (view : Nat) (birdNests cedarPoles : Bool) := birdNests || (decide (view = 2) && cedarPoles)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 12).take 2 = ["רב", "דימי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hama-son-of-rabba-b-avuh» then decide ((paragraph12.drop 2).take 6 = ["רב", "חמא", "בריה", "דרבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (participant «rav-hama-son-of-rabba-b-avuh» = true) ∧
    ((inPassage «rav-dimi» = true ∧
     (words.drop 15).take 4 = ["אמרי", "במערבא", "פסקי", "דארזא"]) ∧
    (amalteraCounts 2 false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n c : Bool) :
    (participant «rav-hama-son-of-rabba-b-avuh» = true) ∧
    ((inPassage «rav-dimi» = true ∧
     (words.drop 27).take 4 = ["אבל", "פסקי", "דארזא", "לא"]) ∧
    (amalteraCounts 1 n false = n ∧ amalteraCounts 1 false c = false ∧ amalteraCounts 2 true c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

end Talmud.CornicesBirdNestsOrCedarPoles
