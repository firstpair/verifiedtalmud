import VerifiedTalmud.Catalog
/-! 77b:3–5. The first flag marks that the husband owns the receptacle (her hand, or her courtyard), the second that the bill and the receptacle come to her together. Her hand is acquired by her husband, yet the bill and her hand come together; so too the bill and the courtyard. The flags are as above. Ravina objects that the husband owns only her earnings, not her hand; Rav Ashi says Rava was troubled by a slave’s hand, which belongs to his master, and answered that the bill and the hand come together. -/
namespace Talmud.SlavesHandAndTheCourtyard
open Catalog

def paragraph3 : List String := ["רבא", "אמר", "אטו", "ידה", "מי", "לא", "קניא", "ליה", "לבעל", "אלא", "גיטה", "וידה", "באין", "כאחד", "הכא", "נמי", "גיטה", "וחצרה", "באין", "כאחד"]
def paragraph4 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "רבא", "יד", "דאשה", "קא", "קשיא", "ליה", "נהי", "דקני", "ליה", "למעשה", "ידיה", "ידה", "גופה", "מי", "קני", "ליה"]
def paragraph5 : List String := ["אמר", "ליה", "רבא", "יד", "העבד", "קא", "קשיא", "ליה", "למ\"ד", "בשטר", "על", "ידי", "עצמו", "יד", "עבד", "כיד", "רבו", "דמיא", "אלא", "גטו", "וידו", "באין", "כאחד", "ה\"נ", "גיטה", "וחצירה", "באין", "כאחד"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev divorceTakesEffect (receptacleHusbands arriveTogether : Bool) : Bool := !receptacleHusbands || arriveTogether

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «ravina-(i)» then decide ((words.drop 20).take 3 = ["אמר", "ליה", "רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 6 = ["הכא", "נמי", "גיטה", "וחצרה", "באין", "כאחד"]) ∧
    (divorceTakesEffect true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 5 = ["יד", "העבד", "קא", "קשיא", "ליה"]) ∧
    (divorceTakesEffect true true = true ∧ divorceTakesEffect false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SlavesHandAndTheCourtyard
