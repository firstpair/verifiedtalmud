import VerifiedTalmud.Catalog
/-! 70a:1, 70a:13. Model only the narrative assumptions about supervision. The first case retains an independent restraint regarding the wine. The second supposes it lost under social pressure. The burglary example leaves a question about who opened the barrels and a further question whether they were opened in search of money. Two independent uncertainties suffice for the answer given here. -/
namespace Talmud.SupervisionAndTwoDoubts
open Catalog

def paragraph1 : List String := ["יצרא", "דיין", "נסך", "לא", "תקיף", "להו", "זונה", "ישראלית", "ועובדי", "כוכבים", "מסובין", "חמרא", "אסור", "מ\"ט", "הואיל", "וזילה", "עלייהו", "בתרייהו", "גרירא"]
def paragraph13 : List String := ["לא", "שאני", "התם", "כיון", "דאיכא", "דפתחי", "לשום", "ממונא", "הוה", "ליה", "ספק", "ספיקא"]
def context69bp12 : List String := ["אמר", "רבא", "זונה", "עובדת", "כוכבים", "וישראל", "מסובין", "אצלה", "חמרא", "שרי", "נהי", "דתקיף", "להו", "יצרא", "דעבירה"]
def context70ap10 : List String := ["הנהו", "גנבי", "דסלקי", "לפומבדיתא", "ופתחו", "חביתא", "טובא", "אמר", "רבא", "חמרא", "שרי", "מ\"ט", "רובא", "גנבי", "ישראל", "נינהו", "הוה", "עובדא", "בנהרדעי", "ואמר", "שמואל", "חמרא", "שרי"]
def context70ap11 : List String := ["כמאן", "כרבי", "אליעזר", "דאמר", "ספק", "ביאה", "טהור"]
def words : List String := paragraph1 ++ paragraph13

def concerns (reliable independent : Bool) := !(reliable && independent)
def doubt (entry purpose : Bool) := entry && purpose

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context69bp12.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shmuel-(amora)» then decide ((context70ap10.drop 19).take 2 = ["ואמר", "שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context70ap11.drop 1).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem supervision :
    (inPassage «rava» = true ∧
     (context69bp12.drop 5).take 5 = ["וישראל", "מסובין", "אצלה", "חמרא", "שרי"] ∧
     (words.drop 0).take 6 = ["יצרא", "דיין", "נסך", "לא", "תקיף", "להו"] ∧
     (words.drop 14).take 5 = ["הואיל", "וזילה", "עלייהו", "בתרייהו", "גרירא"]) ∧
    (concerns true true = false ∧ concerns true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem double (entry purpose : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context70ap10.drop 0).take 7 = ["הנהו", "גנבי", "דסלקי", "לפומבדיתא", "ופתחו", "חביתא", "טובא"] ∧
     (words.drop 22).take 5 = ["כיון", "דאיכא", "דפתחי", "לשום", "ממונא"] ∧
     (words.drop 27).take 4 = ["הוה", "ליה", "ספק", "ספיקא"]) ∧
    (doubt entry purpose = true ↔ entry = true ∧ purpose = true) := by
  refine ⟨by decide, ?_⟩
  cases entry <;> cases purpose <;> decide

end Talmud.SupervisionAndTwoDoubts
