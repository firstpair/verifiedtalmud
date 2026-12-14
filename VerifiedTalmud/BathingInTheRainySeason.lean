import VerifiedTalmud.Catalog
/-! 18b:2–4. The first flag marks a man who came from the field soiled with mud and the second the hot season. Either is reason to bathe, so immersion need not look like a mere rinse. The first flag marks what is permitted on Shabbat and the second a further ban on Yom Kippur. Rava denies any such ban. -/
namespace Talmud.BathingInTheRainySeason
open Catalog

def paragraph2 : List String := ["תינח", "בימות", "החמה", "בימות", "הגשמים", "מאי", "איכא", "למימר", "אמר", "רב", "נחמן", "בר", "יצחק", "פעמים", "שאדם", "בא", "מן", "השדה", "מלוכלך", "בטיט", "ובצואה", "ורוחץ", "אפילו", "בימות", "הגשמים"]
def paragraph3 : List String := ["תינח", "בשבת", "ביוה\"כ", "מאי", "איכא", "למימר"]
def paragraph4 : List String := ["אמר", "רבא", "מי", "איכא", "מידי", "דבשבת", "שרי", "וביוה\"כ", "אסור", "אלא", "הואיל", "ובשבת", "שרי", "ביוה\"כ", "נמי", "שרי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayBathe (dirty summer : Bool) := dirty || summer
abbrev permittedOnYK (permittedOnShabbat extraBan : Bool) := permittedOnShabbat && !extraBan

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 9).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 31).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 12 = ["פעמים", "שאדם", "בא", "מן", "השדה", "מלוכלך", "בטיט", "ובצואה", "ורוחץ", "אפילו", "בימות", "הגשמים"]) ∧
    (mayBathe true s = true ∧ mayBathe false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["מי", "איכא", "מידי", "דבשבת", "שרי"]) ∧
    (permittedOnYK s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BathingInTheRainySeason
