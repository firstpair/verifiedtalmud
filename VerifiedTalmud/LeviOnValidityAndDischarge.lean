import VerifiedTalmud.Catalog
/-! 115a:12–15. Rav Naḥman compares Rav Dimi’s report from Rabbi Livai’s school with Levi’s baraita. In Levi’s timely first-year case a different designation preserves validity without discharging the obligation. Prematurity for the owner or use of a second-year animal defeats validity itself in these cases. -/
namespace Talmud.LeviOnValidityAndDischarge
open Catalog

def paragraph12 : List String := ["ת\"ש", "דכי", "אתא", "רב", "דימי", "אמר", "תנא", "דבי", "ר'", "ליואי", "יכול", "שאני", "מוציא", "אף", "עולת", "מחוסר", "זמן", "בבעלים", "אשם", "נזיר", "ואשם", "מצורע", "(מנין", "ונסיב", "להו", "תלמודא", "לחיובא", "ולא", "ידענא", "מאי", "היא)"]
def paragraph13 : List String := ["מאי", "תלמודא", "אמר", "רבינא", "שור", "מכל", "מקום", "כשב", "מכל", "מקום", "עז", "מכל", "מקום", "הא", "מאי", "רומיא", "כדאמרת"]
def paragraph14 : List String := ["אמר", "ר\"נ", "משום", "[דרמי]", "דתנא", "דבי", "ר'", "ליואי", "אדתני", "לוי", "אשם", "נזיר", "ואשם", "מצורע", "ששחטן", "שלא", "לשמן", "כשירין", "ולא", "עלו", "לבעלים", "לשום", "חובה"]
def paragraph15 : List String := ["שחטן", "מחוסר", "זמן", "בבעלים", "או", "שהיו", "בני", "שתי", "שנים", "ושחטן", "פסולין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev status257 (early secondYear properIntent : Bool) := let valid := !(early || secondYear); (valid, valid && properIntent)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-livai» then decide ((words.drop 8).take 2 = ["ר'", "ליואי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 49).take 1 = ["ר\"נ"]) else
  if p = «levi-b-sisi» then decide ((words.drop 57).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-livai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 1).take 9 = ["דכי", "אתא", "רב", "דימי", "אמר", "תנא", "דבי", "ר'", "ליואי"] ∧
     (words.drop 56).take 2 = ["אדתני", "לוי"] ∧
     (words.drop 62).take 9 = ["ששחטן", "שלא", "לשמן", "כשירין", "ולא", "עלו", "לבעלים", "לשום", "חובה"]) ∧
    (status257 false false false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e y : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-livai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 71).take 11 = ["שחטן", "מחוסר", "זמן", "בבעלים", "או", "שהיו", "בני", "שתי", "שנים", "ושחטן", "פסולין"]) ∧
    (status257 e y false = (false,false) ↔ e = true ∨ y = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases y <;> decide

end Talmud.LeviOnValidityAndDischarge
