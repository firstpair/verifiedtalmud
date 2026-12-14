import VerifiedTalmud.Catalog
/-! 87a:4–6. The first flag says it is the first Festival after her marriage, the second that she hurries eagerly to her father’s house. On the first Festival she eats from her father’s lamb; afterwards only if she is eager to go there. The flags record that the bride was found perfect in her father-in-law’s house and that she hurries to tell of it in her father’s house. Both together describe the bride of the verse. -/
namespace Talmud.BrideEagerForHerFathersHouse
open Catalog

def paragraph4 : List String := ["ורמינהו", "אשה", "רגל", "הראשון", "אוכלת", "משל", "אביה", "מכאן", "ואילך", "רוצה", "אוכלת", "משל", "אביה", "רוצה", "משל", "בעלה"]
def paragraph5 : List String := ["לא", "קשיא", "כאן", "ברדופה", "לילך", "כאן", "בשאינה", "רדופה"]
def paragraph6 : List String := ["דכתיב", "(שיר", "השירים", "ח,", "י)", "אז", "הייתי", "בעיניו", "כמוצאת", "שלום", "וא\"ר", "יוחנן", "ככלה", "שנמצאת", "שלימה", "בבית", "חמיה", "ורדופה", "לילך", "להגיד", "שבחה", "בבית", "אביה", "כדכתיב", "(הושע", "ב,", "יח)", "והיה", "ביום", "ההוא", "נאם", "ה'", "תקראי", "אישי", "ולא", "תקראי", "לי", "עוד", "בעלי", "אמר", "רבי", "יוחנן", "ככלה", "בבית", "חמיה", "ולא", "ככלה", "בבית", "אביה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev eatsFromFather (firstFestival eager : Bool) := firstFestival || eager
abbrev praisedBride (foundPerfect eagerToTell : Bool) := foundPerfect && eagerToTell

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 63).take 4 = ["אמר", "רבי", "יוחנן", "ככלה"]) else
  false

theorem textualCase (f e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["רגל", "הראשון", "אוכלת", "משל", "אביה"]) ∧
    (eatsFromFather f e = true ↔ f = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 66).take 7 = ["ככלה", "בבית", "חמיה", "ולא", "ככלה", "בבית", "אביה"]) ∧
    (praisedBride p e = true ↔ p = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.BrideEagerForHerFathersHouse
