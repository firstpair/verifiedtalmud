import VerifiedTalmud.Catalog
/-! 11a:3–4. Encode location, human access, fruitfulness and object of storage in the order of his contrasts. Compare only the two descriptions in the drought narrative. These are rhetorical categories. -/
namespace Talmud.MunbazAndTheTwoTreasuries
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "מעשה", "במונבז", "המלך", "שבזבז", "אוצרותיו", "ואוצרות", "אבותיו", "בשני", "בצורת", "וחברו", "עליו", "אחיו", "ובית", "אביו", "ואמרו", "לו", "אבותיך", "גנזו", "והוסיפו", "על", "של", "אבותם", "ואתה", "מבזבזם", "אמר", "להם", "אבותי", "גנזו", "למטה", "ואני", "גנזתי", "למעלה", "שנאמר", "(תהלים", "פה,", "יב)", "אמת", "מארץ", "תצמח", "וצדק", "משמים", "נשקף", "אבותי", "גנזו", "במקום", "שהיד", "שולטת", "בו", "ואני", "גנזתי", "במקום", "שאין", "היד", "שולטת", "בו", "שנאמר", "(תהלים", "פט,", "טו)", "צדק", "ומשפט", "מכון", "כסאך"]
def paragraph4 : List String := ["אבותי", "גנזו", "דבר", "שאין", "עושה", "פירות", "ואני", "גנזתי", "דבר", "שעושה", "פירות", "שנאמר", "(ישעיהו", "ג,", "י)", "אמרו", "צדיק", "כי", "טוב", "כי", "פרי", "מעלליהם", "יאכלו", "אבותי", "גנזו", "[אוצרות]", "ממון", "ואני", "גנזתי", "אוצרות", "נפשות", "שנאמר", "(משלי", "יא,", "ל)", "פרי", "צדיק", "עץ", "חיים", "ולוקח", "נפשות", "חכם", "אבותי", "גנזו", "לאחרים", "ואני", "גנזתי", "לעצמי", "שנאמר", "(דברים", "כד,", "יג)", "ולך", "תהיה", "צדקה", "אבותי", "גנזו", "לעולם", "הזה", "ואני", "גנזתי", "לעולם", "הבא", "שנאמר", "(ישעיהו", "נח,", "ח)", "והלך", "לפניך", "צדקך", "כבוד", "ה'", "יאספך:"]

def words : List String := paragraph3 ++ paragraph4
abbrev treasury (charity : Bool) := if charity then ("למעלה", false, true, "נפשות") else ("למטה", true, false, "ממון")

def inPassage (p : Person) : Bool :=
  if p = «munbaz» then decide ((words.drop 3).take 1 = ["במונבז"]) else
  if p = «isaiah» then decide ((words.drop 77).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «munbaz» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 28).take 6 = ["אבותי", "גנזו", "למטה", "ואני", "גנזתי", "למעלה"] ∧
     (words.drop 52).take 5 = ["במקום", "שאין", "היד", "שולטת", "בו"]) ∧
    ((treasury c).1 = "למעלה" ↔ (treasury c).2.1 = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «munbaz» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 71).take 5 = ["ואני", "גנזתי", "דבר", "שעושה", "פירות"] ∧
     (words.drop 92).take 4 = ["ואני", "גנזתי", "אוצרות", "נפשות"]) ∧
    ((treasury c).2.2.1 = true ↔ (treasury c).2.2.2 = "נפשות") := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MunbazAndTheTwoTreasuries
