import VerifiedTalmud.Catalog
/-! 109a:1–2. Count removing the affliction called the princess, stopping tears and thickening the lashes as one each. Rabbi Yosei is taken as ben Ḥalafta. What has no healing use is allowed; among the kinds of dodder all are allowed except the one called teruza. -/
namespace Talmud.EyePaintAndHerbsOnShabbat
open Catalog

def paragraph1 : List String := ["לגיגית", "תקצץ", "יד", "מסמא", "יד", "מחרשת", "יד", "מעלה", "פוליפוס", "תניא", "רבי", "נתן", "אומר", "בת", "חורין", "היא", "זו", "ומקפדת", "עד", "שירחוץ", "ידיו", "ג'", "פעמים", "א\"ר", "יוחנן", "פוך", "מעביר", "בת", "מלך", "ופוסק", "את", "הדמעה", "ומרבה", "שיער", "בעפעפים", "תניא", "נמי", "הכי", "רבי", "יוסי", "אומר", "פוך", "מעביר", "בת", "מלך", "ופוסק", "את", "הדמעה", "ומרבה", "שיער", "בעפעפים"]
def paragraph2 : List String := ["ואמר", "מר", "עוקבא", "אמר", "שמואל", "עלין", "אין", "בהם", "משום", "רפואה", "אמר", "רב", "יוסף", "כוסברתא", "אין", "בה", "משום", "רפואה", "אמר", "רב", "ששת", "כשות", "אין", "בהן", "משום", "רפואה", "אמר", "רב", "יוסף", "כוסברתא", "אפילו", "לדידי", "קשה", "לי", "אמר", "רב", "ששת", "גרגירא", "אפילו", "לדידי", "מעלי", "ואמר", "מר", "עוקבא", "אמר", "שמואל", "כל", "מיני", "כשות", "שרו", "לבר", "מטרוזא"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (curative isTeruza : Bool) := !curative && !isTeruza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 10).take 3 = ["רבי", "נתן", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["יוחנן", "פוך"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «mar-ukva» then decide ((words.drop 52).take 2 = ["מר", "עוקבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 54).take 3 = ["אמר", "שמואל", "עלין"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 62).take 2 = ["רב", "יוסף"]) else
  if p = «rav-sheshet» then decide ((words.drop 70).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 25).take 10 = ["פוך", "מעביר", "בת", "מלך", "ופוסק", "את", "הדמעה", "ומרבה", "שיער", "בעפעפים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 56).take 5 = ["עלין", "אין", "בהם", "משום", "רפואה"] ∧
     (words.drop 97).take 6 = ["כל", "מיני", "כשות", "שרו", "לבר", "מטרוזא"]) ∧
    (permitted false t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.EyePaintAndHerbsOnShabbat
