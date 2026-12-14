import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40a:13–14. The flags mark an egg with one wide and one pointed end, and the yolk inside the white. Such an egg is kosher; an egg with both ends alike is not. Rava adds that the yolk test applies when the egg is beaten. The flags mark non-kosher fish laying eggs and deleting the words. He holds that non-kosher fish do not lay eggs, so no signs of roe are needed. -/
namespace Talmud.SignsOfKosherEggs
open Catalog

def paragraph13 : List String := ["ואלו", "הן", "סימני", "ביצים", "כל", "שכודרת", "ועגולגלת", "ראשה", "אחד", "כד", "וראשה", "אחד", "חד", "טהורה", "ב'", "ראשיה", "חדין", "וב'", "ראשיה", "כדין", "טמאה", "חלמון", "מבחוץ", "וחלבון", "מבפנים", "טמאה", "חלבון", "מבחוץ", "וחלמון", "מבפנים", "טהור", "חלבון", "וחלמון", "מעורבין", "זה", "בזה", "זו", "היא", "ביצת", "השרץ", "אמר", "רבא", "כשנימוחו"]
def paragraph14 : List String := ["ולרבי", "דוסתאי", "דמן", "בירי", "דאמר", "סמי", "מכאן", "עוברן"]

def words : List String := paragraph13 ++ paragraph14
abbrev kosherEgg (oneEndPointed yolkInside : Bool) : Bool := oneEndPointed && yolkInside
abbrev needsRoeSigns (nonKosherLay deleteRoe : Bool) : Bool := nonKosherLay && !deleteRoe

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 40).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-dostai-of-biri» then decide ((words.drop 44).take 3 = ["דוסתאי", "דמן", "בירי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-dostai-of-biri» = true ∧
     (words.drop 7).take 7 = ["ראשה", "אחד", "כד", "וראשה", "אחד", "חד", "טהורה"]) ∧
    (kosherEgg true true = true ∧ kosherEgg false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-dostai-of-biri» = true ∧
     (words.drop 48).take 3 = ["סמי", "מכאן", "עוברן"]) ∧
    (needsRoeSigns n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SignsOfKosherEggs
