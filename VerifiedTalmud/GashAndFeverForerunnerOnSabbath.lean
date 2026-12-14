import VerifiedTalmud.Catalog
/-! 28a:13–15. Shmuel: a sword gash is a danger to life, so it overrides the Sabbath like an internal wound. The flags mark danger and an internal wound. Rava calls the abscess a forerunner of fever, but only when its head has not whitened. The flags mark a whitened head and a forerunner of fever. -/
namespace Talmud.GashAndFeverForerunnerOnSabbath
open Catalog

def paragraph13 : List String := ["אמר", "שמואל", "האי", "פדעתא", "סכנתא", "היא", "ומחללין", "עליה", "את", "השבת", "מאי", "אסותא", "למיפסק", "דמא", "תחלי", "בחלא", "לאסוקי", "גרדא", "דיבלא", "וגירדא", "דאסנא", "או", "ניקרא", "מקילקלתא"]
def paragraph14 : List String := ["אמר", "רב", "ספרא", "האי", "עינבתא", "פרוונקא", "דמלאכא", "דמותא", "היא", "מאי", "אסותא", "טיגנא", "בדובשא", "או", "כרפסא", "בטילייא", "אדהכי", "והכי", "ליתי", "עינבתא", "בת", "מינא", "וניגנדר", "עילוי", "חיורתי", "לחיורתי", "ואוכמתי", "לאוכמתי"]
def paragraph15 : List String := ["אמר", "רבא", "האי", "סימטא", "פרוונקא", "דאשתא", "היא", "מאי", "אסותא", "למחייה", "שיתין", "איתקוטלי", "וליקרעיה", "שתי", "וערב", "והני", "מילי", "דלא", "חיור", "רישיה", "אבל", "חיור", "רישיה", "לית", "לן", "בה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayDesecrate (danger internal : Bool) := danger || internal
abbrev needsRemedy (whiteHead forerunnerOfFever : Bool) := forerunnerOfFever && !whiteHead

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rav-safra» then decide ((words.drop 25).take 2 = ["רב", "ספרא"]) else
  if p = «rava» then decide ((words.drop 53).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["האי", "פדעתא", "סכנתא", "היא", "ומחללין", "עליה", "את", "השבת"]) ∧
    (mayDesecrate true i = true ∧ mayDesecrate false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 11 = ["והני", "מילי", "דלא", "חיור", "רישיה", "אבל", "חיור", "רישיה", "לית", "לן", "בה"]) ∧
    (needsRemedy true f = false ∧ needsRemedy false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GashAndFeverForerunnerOnSabbath
