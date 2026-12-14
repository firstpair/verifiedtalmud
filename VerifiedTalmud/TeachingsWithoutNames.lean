import VerifiedTalmud.Catalog
/-! 14a:1–2. The flags record that their teaching is studied and that their names are mentioned. The formula says “they said in the name of Rabbi Meir.” Rava remarks that even Rabbi, for all his humility, taught it in that indirect form. -/
namespace Talmud.TeachingsWithoutNames
open Catalog

def paragraph1 : List String := ["לא", "היה", "קרב", "אמר", "לו", "מי", "הם", "הללו", "שמימיהם", "אנו", "שותים", "ושמותם", "אין", "אנו", "מזכירים", "אמר", "ליה", "בני", "אדם", "שבקשו", "לעקור", "כבודך", "וכבוד", "בית", "אביך"]
def paragraph2 : List String := ["אמר", "ליה", "(קהלת", "ט,", "ו)", "גם", "אהבתם", "גם", "שנאתם", "גם", "קנאתם", "כבר", "אבדה", "אמר", "ליה", "(תהלים", "ט,", "ז)", "האויב", "תמו", "חרבות", "לנצח", "אמר", "ליה", "הני", "מלי", "היכא", "דאהנו", "מעשייהו", "רבנן", "לא", "אהנו", "מעשייהו", "הדר", "אתני", "ליה", "אמרו", "משום", "רבי", "מאיר", "אילו", "היה", "תמורה", "לא", "היה", "קרב", "אמר", "רבא", "אפילו", "רבי", "דענוותנא", "הוא", "תנא", "אמרו", "משום", "ר\"מ", "אמר", "ר\"מ", "לא", "אמר"]

def words : List String := paragraph1 ++ paragraph2
abbrev credited (taught named : Bool) := taught && named
abbrev directQuote (hedged : Bool) := !hedged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 63).take 2 = ["רבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 71).take 2 = ["אמר", "רבא"]) else
  if p = «rabi» then decide ((words.drop 73).take 2 = ["אפילו", "רבי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 7 = ["שמימיהם", "אנו", "שותים", "ושמותם", "אין", "אנו", "מזכירים"]) ∧
    (credited true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 61).take 10 = ["אמרו", "משום", "רבי", "מאיר", "אילו", "היה", "תמורה", "לא", "היה", "קרב"]) ∧
    (directQuote h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TeachingsWithoutNames
