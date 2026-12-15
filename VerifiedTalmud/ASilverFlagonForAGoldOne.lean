import VerifiedTalmud.Catalog
/-! 39a:2–3. The first flag marks that what was left is worth more than what was taken, the second that it was taken openly. Robbers who take a silver flagon and leave a gold one are welcome; so Adam lost a rib and was given a woman to serve him. The flags are as before. Meat roasted before his eyes became repulsive to the emperor; had the rib been taken from Adam openly, Eve would likewise have been repulsive to him. -/
namespace Talmud.ASilverFlagonForAGoldOne
open Catalog

def paragraph2 : List String := ["א\"ל", "כופר", "לרבן", "גמליאל", "אלהיכם", "גנב", "הוא", "דכתיב", "(בראשית", "ב,", "כא)", "ויפל", "ה'", "אלהים", "תרדמה", "על", "האדם", "ויישן", "אמרה", "ליה", "ברתיה", "שבקיה", "דאנא", "מהדרנא", "ליה", "אמרה", "ליה", "תנו", "לי", "דוכוס", "אחד", "א\"ל", "למה", "ליך", "ליסטין", "באו", "עלינו", "הלילה", "ונטלו", "ממנו", "קיתון", "של", "כסף", "והניחו", "לנו", "קיתון", "של", "זהב", "אמר", "לה", "ולוואי", "שיבא", "עלינו", "בכל", "יום", "ולא", "יפה", "היה", "לו", "לאדם", "הראשון", "שנטלו", "ממנו", "צלע", "אחת", "ונתנו", "לו", "שפחה", "לשמשו"]
def paragraph3 : List String := ["אמר", "לה", "הכי", "קאמינא", "אלא", "לשקליה", "בהדיא", "אמרה", "ליה", "אייתו", "לי", "אומצא", "דבישרא", "אייתו", "לה", "אותבה", "תותי", "בחשא", "אפיקתה", "אמרה", "ליה", "אכול", "מהאי", "אמר", "לה", "מאיסא", "לי", "אמרה", "ליה", "ואדם", "הראשון", "נמי", "אי", "הות", "שקילה", "בהדיא", "הוה", "מאיסא", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev acceptable (betterGift takenOpenly : Bool) : Bool := betterGift && !takenOpenly

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["לרבן", "גמליאל"]) else
  if p = «adam» then decide ((words.drop 59).take 1 = ["לאדם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «adam» = true ∧
     (words.drop 38).take 10 = ["ונטלו", "ממנו", "קיתון", "של", "כסף", "והניחו", "לנו", "קיתון", "של", "זהב"]) ∧
    (acceptable true false = true ∧ acceptable false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «adam» = true ∧
     (words.drop 98).take 10 = ["ואדם", "הראשון", "נמי", "אי", "הות", "שקילה", "בהדיא", "הוה", "מאיסא", "ליה"]) ∧
    (acceptable g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ASilverFlagonForAGoldOne
