import VerifiedTalmud.Catalog
/-! 35b:10–12. The first flag selects Rabbi Meir’s view, which presumes the person was alive at the touch; the Rabbis judge all impurities by the time they are found. Rabbi Yirmeya sets the Mishnah where a creeping thing lay on the teruma through all of twilight. The second flag marks a case of mere doubt, which is absent there, so even Rabbi Yose cannot treat the eruv as valid. -/
namespace Talmud.MeirPresumesTheTouchedManAlive
open Catalog

def paragraph10 : List String := ["ורמי", "דאורייתא", "אדאורייתא", "לרבי", "מאיר"]
def paragraph11 : List String := ["דתנן", "נגע", "באחד", "בלילה", "ואינו", "יודע", "אם", "חי", "אם", "מת", "ולמחר", "השכים", "ומצאו", "מת", "רבי", "מאיר", "מטהר", "וחכמים", "מטמאין", "שכל", "הטמאות", "כשעת", "מציאתן"]
def paragraph12 : List String := ["אמר", "רבי", "ירמיה", "משנתנו", "שהיה", "עליה", "שרץ", "כל", "בין", "השמשות", "אי", "הכי", "בהא", "לימא", "רבי", "יוסי", "ספק", "עירוב", "כשר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev touchedIsPure (meirView foundDead : Bool) := meirView || !foundDead
abbrev eruvValid (yoseView onlyDoubt : Bool) := yoseView && onlyDoubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 29).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 42).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 5 = ["רבי", "מאיר", "מטהר", "וחכמים", "מטמאין"]) ∧
    (touchedIsPure true d = true ∧ touchedIsPure false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 32).take 6 = ["שהיה", "עליה", "שרץ", "כל", "בין", "השמשות"]) ∧
    (eruvValid y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MeirPresumesTheTouchedManAlive
