import VerifiedTalmud.Catalog
/-! 90a:10–11. Rav Pappa says the two rulings address different acts, removing the nerve and bringing it up to the altar; Rav Naḥman bar Yitzḥak says they disagree about bringing it up. The first flag says the case is removing the nerve, the second that it is bringing it up to the altar; Rav Pappa applies the prohibition of the nerve to removing it only. -/
namespace Talmud.RemovingOrOfferingTheSciaticNerve
open Catalog

def paragraph10 : List String := ["איכא", "דאמרי", "אמר", "רב", "פפא", "ולא", "פליגי", "כאן", "לחלצו", "וכאן", "להעלותו"]
def paragraph11 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "להעלותו", "פליגי", "דתניא", "(ויקרא", "א,", "ט)", "והקטיר", "הכהן", "את", "הכל", "המזבחה", "לרבות", "העצמות", "והגידין", "והקרנים", "והטלפים"]

def words : List String := paragraph10 ++ paragraph11
abbrev disputeAboutOffering (p : Person) : Bool := decide (p = «rav-nahman-b-yitzhak»)
abbrev forbiddenToRemove (removing offering : Bool) : Bool := removing && !offering

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["רב", "פפא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 11).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 11 = ["איכא", "דאמרי", "אמר", "רב", "פפא", "ולא", "פליגי", "כאן", "לחלצו", "וכאן", "להעלותו"]) ∧
    (disputeAboutOffering «rav-pappa» = false ∧ disputeAboutOffering «rav-nahman-b-yitzhak» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 11).take 7 = ["רב", "נחמן", "בר", "יצחק", "אמר", "להעלותו", "פליגי"]) ∧
    (forbiddenToRemove a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RemovingOrOfferingTheSciaticNerve
