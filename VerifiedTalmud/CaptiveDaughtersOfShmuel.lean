import VerifiedTalmud.Catalog
/-! 23a:14–18. The flags record her own report of captivity and the presence of witnesses to it. The model follows the rule that the mouth that forbade is the mouth that permitted. Rav Ashi limits the saying of Shmuel’s father. Witnesses of captivity alone do not undo it, witnesses of defilement do. -/
namespace Talmud.CaptiveDaughtersOfShmuel
open Catalog

def paragraph14 : List String := ["הני", "שבוייתא", "דאתיין", "לנהרדעא", "אותיב", "אבוה", "דשמואל", "נטורי", "בהדייהו", "א\"ל", "שמואל", "ועד", "האידנא", "מאן", "נטרינהו", "א\"ל", "אילו", "בנתך", "הווין", "מי", "הוית", "מזלזל", "בהו", "כולי", "האי"]
def paragraph15 : List String := ["הואי", "(קהלת", "י,", "ה)", "כשגגה", "שיוצא", "מלפני", "השליט", "ואישתביין", "בנתיה", "דמר", "שמואל", "ואסקינהו", "לארעא", "דישראל", "אוקמן", "לשבויינהו", "מאבראי", "ועיילי", "לבי", "מדרשא", "דר'", "חנינא", "הא", "אמרה", "נשביתי", "וטהורה", "אני", "והא", "אמרה", "נשביתי", "וטהורה", "אני", "שרינהו"]
def paragraph16 : List String := ["סוף", "עול", "אתו", "שבויינהו", "אמר", "רבי", "חנינא", "בנן", "דמוריין", "אינון", "איגלאי", "מילתא", "דבנתיה", "דמר", "שמואל", "הווין"]
def paragraph17 : List String := ["אמר", "ליה", "רבי", "חנינא", "לרב", "שמן", "בר", "אבא", "פוק", "איטפל", "בקרובותיך", "אמר", "ליה", "לרבי", "חנינא", "והאיכא", "עדים", "במדינת", "הים", "השתא", "מיהת", "ליתנהו", "קמן", "עדים", "בצד", "אסתן", "ותאסר", "טעמא", "דלא", "אתו", "עדים", "הא", "אתו", "עדים", "מיתסרא"]
def paragraph18 : List String := ["והאמר", "אבוה", "דשמואל", "כיון", "שהתירוה", "לינשא", "אף", "על", "פי", "שלא", "נשאת", "אמר", "רב", "אשי", "עדי", "טומאה", "איתמר:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev believed (selfReported witnesses : Bool) := selfReported && !witnesses
abbrev stays (permitted defilementWitnesses : Bool) := permitted && !defilementWitnesses

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 5).take 2 = ["אבוה", "דשמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 2 = ["דמר", "שמואל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 47).take 1 = ["חנינא"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 80).take 3 = ["שמן", "בר", "אבא"]) else
  if p = «rav-ashi» then decide ((words.drop 123).take 1 = ["אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 5 = ["הא", "אמרה", "נשביתי", "וטהורה", "אני"]) ∧
    (believed true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 113).take 8 = ["כיון", "שהתירוה", "לינשא", "אף", "על", "פי", "שלא", "נשאת"] ∧
     (words.drop 124).take 3 = ["עדי", "טומאה", "איתמר:"]) ∧
    (stays true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CaptiveDaughtersOfShmuel
