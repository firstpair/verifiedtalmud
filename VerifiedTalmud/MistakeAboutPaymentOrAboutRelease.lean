import VerifiedTalmud.Catalog
/-! 106a:3–6. Keep the intent to release fixed. Record disqualification for levirate marriage first and freedom to marry elsewhere second. The first act was understood as marrying her. In these examples the two effects diverge precisely when intent to release is missing. -/
namespace Talmud.MistakeAboutPaymentOrAboutRelease
open Catalog

def paragraph3 : List String := ["אלא", "כל", "שאומרים", "לו", "חלוץ", "לה", "ע\"מ", "שתתן", "לך", "מאתים", "זוז", "תניא", "נמי", "הכי", "חליצה", "מוטעת", "כשירה", "אי", "זו", "היא", "חליצה", "מוטעת", "כל", "שאומרים", "חלוץ", "לה", "על", "מנת", "שתתן", "לך", "מאתים", "זוז"]
def paragraph4 : List String := ["ומעשה", "באשה", "אחת", "שנפלה", "לפני", "יבם", "שאין", "הגון", "לה", "ואמרו", "לו", "חלוץ", "לה", "על", "מנת", "שתתן", "לך", "מאתים", "זוז", "ובא", "מעשה", "לפני", "רבי", "חייא", "והכשירה"]
def paragraph5 : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "חייא", "בר", "אבא", "אמר", "לה", "בתי", "עמודי", "אמרה", "ליה", "אימא", "ישיבתה", "זו", "היא", "עמידתה", "אמר", "לה", "ידעת", "ליה", "אמרה", "ליה", "אין", "ממונא", "הוא", "דחזא", "לה", "וקבעי", "למיכליה", "מינה"]
def paragraph6 : List String := ["אמר", "לה", "לא", "ניחא", "לך", "אמרה", "ליה", "לא", "אמר", "ליה", "חלוץ", "לה", "ובכך", "אתה", "כונסה", "לבתר", "דחלץ", "לה", "אמר", "ליה", "השתא", "מינך", "אפסלא", "לה", "חלוץ", "לה", "חליצה", "מעלייתא", "כי", "היכי", "דתישתרי", "לעלמא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev effects (intendsRelease _paid : Bool) := (true,intendsRelease)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 53).take 3 = ["לפני", "רבי", "חייא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 60).take 4 = ["דרבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 14).take 3 = ["חליצה", "מוטעת", "כשירה"] ∧
     (words.drop 45).take 12 = ["על", "מנת", "שתתן", "לך", "מאתים", "זוז", "ובא", "מעשה", "לפני", "רבי", "חייא", "והכשירה"]) ∧
    (effects true p = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 99).take 5 = ["חלוץ", "לה", "ובכך", "אתה", "כונסה"] ∧
     (words.drop 109).take 8 = ["השתא", "מינך", "אפסלא", "לה", "חלוץ", "לה", "חליצה", "מעלייתא"]) ∧
    ((effects i false).1 ≠ (effects i false).2 ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MistakeAboutPaymentOrAboutRelease
