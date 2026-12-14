import VerifiedTalmud.Catalog
/-! 152b:2–3. It concerned a gift in which the dying man improved the recipient’s power. Rava explains the gesture. The deed says “and we acquired from him, in addition to this gift”. The flags mark an act of acquisition and its being written as an addition to the gift. -/
namespace Talmud.ImprovingHisPowerAndAddingToTheGift
open Catalog

def paragraph2 : List String := ["כי", "קם", "אמר", "רב", "נחמן", "בר", "יצחק", "לרבא", "מאי", "אחוי", "לך", "אמר", "ליה", "במיפה", "את", "כחו"]
def paragraph3 : List String := ["היכי", "דמי", "מיפה", "את", "כחו", "אמר", "רב", "חסדא", "וקנינא", "מיניה", "מוסיף", "על", "מתנתא", "דא"]

def words : List String := paragraph2 ++ paragraph3
abbrev strengthened (acquisition addsToGift : Bool) : Bool := acquisition && addsToGift
abbrev explainer (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 7).take 2 = ["לרבא", "מאי"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 8 = ["מאי", "אחוי", "לך", "אמר", "ליה", "במיפה", "את", "כחו"]) ∧
    (explainer «rava» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 6 = ["וקנינא", "מיניה", "מוסיף", "על", "מתנתא", "דא"]) ∧
    (strengthened a d = true ↔ (a = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.ImprovingHisPowerAndAddingToTheGift
