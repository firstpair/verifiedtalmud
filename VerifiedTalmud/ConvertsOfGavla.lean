import VerifiedTalmud.Catalog
/-! 46a:14–16. The fathers were circumcised but had not immersed; the flag marks a Jewish mother. Rabbi Yoḥanan holds the child of a gentile and a Jewish woman to be a mamzer. Rabbi Yoḥanan requires both circumcision and immersion. -/
namespace Talmud.ConvertsOfGavla
open Catalog

def paragraph14 : List String := ["ר'", "חייא", "בר", "אבא", "איקלע", "לגבלא", "חזא", "בנות", "ישראל", "דמעברן", "מגרים", "שמלו", "ולא", "טבלו", "וחזא", "חמרא", "דישראל", "דמזגי", "עובדי", "כוכבים", "ושתו", "ישראל", "וחזא", "תורמוסין", "דשלקי", "עובדי", "כוכבים", "ואכלי", "ישראל", "ולא", "אמר", "להו", "ולא", "מידי"]
def paragraph15 : List String := ["אתא", "לקמיה", "דר'", "יוחנן", "א\"ל", "צא", "והכרז", "על", "בניהם", "שהם", "ממזרים", "ועל", "יינם", "משום", "יין", "נסך", "ועל", "תורמוסן", "משום", "בישולי", "עובדי", "כוכבים", "לפי", "שאינן", "בני", "תורה"]
def paragraph16 : List String := ["על", "בניהן", "שהם", "ממזרים", "ר'", "יוחנן", "לטעמיה", "דאמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "לעולם", "אין", "גר", "עד", "שימול", "ויטבול", "וכיון", "דלא", "טביל", "עובד", "כוכבים", "הוא", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev isConvert (circumcised immersed : Bool) := circumcised && immersed
abbrev mamzer (fatherIsJew motherIsJew : Bool) := !fatherIsJew && motherIsJew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 64).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 88).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 39).take 6 = ["צא", "והכרז", "על", "בניהם", "שהם", "ממזרים"]) ∧
    (mamzer (isConvert true false) m = m ∧ mamzer (isConvert true true) true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 75).take 6 = ["לעולם", "אין", "גר", "עד", "שימול", "ויטבול"]) ∧
    (isConvert true false = false ∧ isConvert false true = false ∧ isConvert true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsOfGavla
