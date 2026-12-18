import VerifiedTalmud.Catalog
import VerifiedTalmud.RestitutionScope
/-! 98b:10. Rabba continues the explanation at 98b:9. Under the Rabbis’ rule the owner claims that timely return would have allowed the ox to be absent. Hold the other requirements for judgment fixed. Use the identity already indexed for the same baraita at 98b:6–7. On Rabba’s alternative the issue is judgment in absence. Even removal would not prevent judgment on this view. -/
namespace Talmud.TheMissingOxAndTheBaileesAnswer
open Catalog

def words : List String := ["רבנן", "סברי", "אין", "גומרין", "דינו", "של", "שור", "שלא", "בפניו", "דאמר", "ליה", "אי", "אייתיתיה", "ניהליה", "הוה", "מעריקנא", "ליה", "לאגמא", "השתא", "מסרתיה", "ביד", "מאן", "דלא", "מצינא", "לאישתעויי", "דינא", "בהדיה", "ור'", "יעקב", "סבר", "גומרין", "דינו", "של", "שור", "שלא", "בפניו", "דאמר", "ליה", "מאי", "עבדי", "ליה", "סוף", "סוף", "הוה", "גמרי", "ליה", "דינא", "שלא", "בפניו"]

abbrev sentence1506 (absentAllowed present : Bool) := absentAllowed || present
abbrev loss1506 (absentAllowed couldRemove : Bool) := sentence1506 absentAllowed true && !sentence1506 absentAllowed (!couldRemove)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["רבנן", "סברי"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 27).take 2 = ["ור'", "יעקב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 2).take 7 = ["אין", "גומרין", "דינו", "של", "שור", "שלא", "בפניו"] ∧
     (words.drop 11).take 7 = ["אי", "אייתיתיה", "ניהליה", "הוה", "מעריקנא", "ליה", "לאגמא"]) ∧
    (loss1506 false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 3).take 6 = ["גומרין", "דינו", "של", "שור", "שלא", "בפניו"] ∧
     (words.drop 41).take 8 = ["סוף", "סוף", "הוה", "גמרי", "ליה", "דינא", "שלא", "בפניו"]) ∧
    (Talmud.RestitutionScope.alternative False (loss1506 false c ≠ loss1506 true c) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  unfold Talmud.RestitutionScope.alternative
  cases c <;> decide

end Talmud.TheMissingOxAndTheBaileesAnswer
