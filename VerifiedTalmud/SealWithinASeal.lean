import VerifiedTalmud.Catalog
/-! 31a:9–10. The first flag marks Rabbi Yoḥanan’s view, the second a double seal; he holds even wine is secured by it, while Rabbi Elazar excepts wine. Rabbi Elazar here is the Amora, taken as Rabbi Elazar ben Pedat; ר"א of the Rabbis’ dispute is left unnamed. The first flag marks a basin over the barrel’s mouth, the second that it is smeared with clay and stamped; both are needed for a double seal. -/
namespace Talmud.SealWithinASeal
open Catalog

def paragraph9 : List String := ["איכא", "דאמרי", "א\"ר", "אלעזר", "הכל", "משתמר", "בחותם", "בתוך", "חותם", "חוץ", "מן", "היין", "שאין", "משתמר", "בחותם", "בתוך", "חותם", "ורבי", "יוחנן", "אמר", "אפילו", "יין", "משתמר", "בחותם", "בתוך", "חותם", "ותרוייהו", "כרבנן", "מר", "סבר", "כי", "פליגי", "רבנן", "עליה", "דר\"א", "בחותם", "אחד", "אבל", "בחותם", "בתוך", "חותם", "שרו", "ומר", "סבר", "אפילו", "חותם", "בתוך", "חותם", "אסרי"]
def paragraph10 : List String := ["היכי", "דמי", "חותם", "בתוך", "חותם", "אמר", "רבא", "אגנא", "דפומא", "דחביתא", "שריקא", "וחתימא", "הוי", "חותם", "בתוך", "חותם", "ואי", "לא", "לא", "דיקולא", "ומיהדק", "הוי", "חותם", "בתוך", "חותם", "לא", "מיהדק", "לא", "הוי", "חותם", "בתוך", "חותם", "נוד", "בדיסקיא", "חתימת", "פיו", "למטה", "הוי", "חותם", "בתוך", "חותם", "פיו", "למעלה", "לא", "הוי", "חותם", "בתוך", "חותם", "וכי", "כייף", "פומיה", "לגיו", "וצייר", "וחתים", "הוי", "חותם", "בתוך", "חותם"]

def words : List String := paragraph9 ++ paragraph10
abbrev wineSecure (followsYohanan doubleSeal : Bool) := followsYohanan && doubleSeal
abbrev isDoubleSeal (basinOverMouth smearedAndStamped : Bool) := basinOverMouth && smearedAndStamped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["א\"ר", "אלעזר", "הכל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rava» then decide ((words.drop 54).take 3 = ["אמר", "רבא", "אגנא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["אפילו", "יין", "משתמר", "בחותם", "בתוך", "חותם"]) ∧
    (wineSecure true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 5 = ["אגנא", "דפומא", "דחביתא", "שריקא", "וחתימא"]) ∧
    (isDoubleSeal true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SealWithinASeal
