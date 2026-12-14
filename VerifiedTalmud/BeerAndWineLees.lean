import VerifiedTalmud.Catalog
/-! 96b:1–3. A true flag marks wine and a false one beer. The third flag marks following the view of “others,” which Rabba and Rav Yosef reject. -/
namespace Talmud.BeerAndWineLees
open Catalog

def paragraph1 : List String := ["ושמואל", "אמר", "חמרא", "אכתפא", "דמאריה", "שוואר"]
def paragraph2 : List String := ["עבד", "רב", "יוסף", "עובדא", "כוותיה", "דרב", "בשיכרא", "וכוותיה", "דשמואל", "בחמרא", "והלכתא", "כוותיה", "דשמואל:"]
def paragraph3 : List String := ["ת\"ר", "אחד", "שכר", "תמרים", "ואחד", "שכר", "שעורים", "ואחד", "שמרי", "יין", "מברכין", "עליהם", "שהכל", "נהיה", "בדברו", "אחרים", "אומרים", "שמרים", "שיש", "בהם", "טעם", "יין", "מברך", "עליהן", "בורא", "פרי", "הגפן", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "אין", "הלכה", "כאחרים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev followed (wine : Bool) : Person := if wine then «shmuel-(amora)» else «rav»
abbrev vineBlessing (lees tasteOfWine followOthers : Bool) := lees && tasteOfWine && followOthers

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["ושמואל", "אמר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 3 = ["עבד", "רב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["כוותיה", "דרב", "בשיכרא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 46).take 3 = ["רבה", "ורב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 6 = ["כוותיה", "דרב", "בשיכרא", "וכוותיה", "דשמואל", "בחמרא"]) ∧
    (followed true = «shmuel-(amora)» ∧ followed false = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 51).take 3 = ["אין", "הלכה", "כאחרים"]) ∧
    (vineBlessing l t false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.BeerAndWineLees
