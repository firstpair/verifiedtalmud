import VerifiedTalmud.Catalog
/-! 9b:16–17. The first flag marks one who juxtaposes the blessing of redemption to the prayer, the second a loss of money. One who juxtaposes them is not harmed all that day, so a loss does not count as harm for him. The first flag marks kings of Israel, the second kings of the nations. Rabbi Zeira’s payment to see the king was no harm, since Rabbi Yoḥanan taught that one should run to greet kings of Israel and even kings of the nations. -/
namespace Talmud.JuxtaposingRedemptionAndRunningToKings
open Catalog

def paragraph16 : List String := ["העיד", "ר\"י", "בן", "אליקים", "משום", "קהלא", "קדישא", "דבירושלים", "כל", "הסומך", "גאולה", "לתפלה", "אינו", "נזוק", "כל", "היום", "כולו"]
def paragraph17 : List String := ["א\"ר", "זירא", "איני", "והא", "אנא", "סמכי", "ואיתזקי", "א\"ל", "במאי", "איתזקת", "דאמטיית", "אסא", "לבי", "מלכא", "התם", "נמי", "מבעי", "לך", "למיהב", "אגרא", "למחזי", "אפי", "מלכא", "דא\"ר", "יוחנן", "לעולם", "ישתדל", "אדם", "לרוץ", "לקראת", "מלכי", "ישראל", "ולא", "לקראת", "מלכי", "ישראל", "בלבד", "אלא", "אפילו", "לקראת", "מלכי", "עכו\"ם", "שאם", "יזכה", "יבחין", "בין", "מלכי", "ישראל", "למלכי", "עכו\"ם."]

def words : List String := paragraph16 ++ paragraph17
abbrev harmed (juxtaposed paid : Bool) : Bool := !juxtaposed && paid
abbrev runToGreet (israelite gentile : Bool) : Bool := israelite || gentile

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 18).take 1 = ["זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 9 = ["כל", "הסומך", "גאולה", "לתפלה", "אינו", "נזוק", "כל", "היום", "כולו"]) ∧
    (harmed true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 7 = ["לעולם", "ישתדל", "אדם", "לרוץ", "לקראת", "מלכי", "ישראל"]) ∧
    (runToGreet true g = true ∧ runToGreet false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.JuxtaposingRedemptionAndRunningToKings
