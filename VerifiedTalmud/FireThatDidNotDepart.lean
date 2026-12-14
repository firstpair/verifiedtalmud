import VerifiedTalmud.Catalog
/-! 61b:7. The flags mark a fire gone for good and a fire present at times. It did not depart in a way that nullified it. Rav Naḥman bar Yitzḥak is cited by abbreviation and is not linked. The Rabbis say it sent out sparks; Rav Pappa says it moved like a lodger, sometimes here and sometimes there, so it remained present. -/
namespace Talmud.FireThatDidNotDepart
open Catalog

def words : List String := ["ר\"נ", "בר", "יצחק", "אמר", "מאי", "לא", "נסתלקה", "לא", "נסתלקה", "לבטלה", "מאי", "היא", "רבנן", "אמרי", "שביבא", "הוה", "משדרא", "רב", "פפא", "אמר", "אושפיזא", "הוה", "נקט", "וזימנין", "הכא", "וזימנין", "הכא"]

abbrev fireRemained (departedForGood sometimesHere : Bool) : Bool := !departedForGood || sometimesHere

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 17).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 3 = ["לא", "נסתלקה", "לבטלה"]) ∧
    (fireRemained false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 23).take 4 = ["וזימנין", "הכא", "וזימנין", "הכא"]) ∧
    (fireRemained d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FireThatDidNotDepart
