import VerifiedTalmud.Catalog
/-! 156a:9–10. The second day gives a short temper, the third wealth, the fourth wisdom. The flags record a birth on Shabbat and that the great day of Shabbat was desecrated on his account. Rava bar Rav Sheila adds that he will be called great and holy; Rav Naḥman bar Yitzḥak glosses the Friday birth. -/
namespace Talmud.BornOnTheDayOfLights
open Catalog

def paragraph9 : List String := ["האי", "מאן", "דבתרי", "בשבא", "יהי", "גבר", "רגזן", "מ\"ט", "משום", "דאיפליגו", "ביה", "מיא", "האי", "מאן", "דבתלתא", "בשבא", "יהי", "גבר", "עתיר", "וזנאי", "יהא", "מ\"ט", "משום", "דאיברו", "ביה", "עשבים", "האי", "מאן", "דבארבעה", "בשבא", "יהי", "גבר", "חכים)", "ונהיר", "מ\"ט", "משום", "דאיתלו", "ביה", "מאורות"]
def paragraph10 : List String := ["האי", "מאן", "דבחמשה", "בשבא", "יהי", "גבר", "גומל", "חסדים", "מ\"ט", "משום", "דאיברו", "ביה", "דגים", "ועופות", "האי", "מאן", "דבמעלי", "שבתא", "יהי", "גבר", "חזרן", "אמר", "ר\"נ", "בר", "יצחק", "חזרן", "במצות", "האי", "מאן", "דבשבתא", "יהי", "בשבתא", "ימות", "על", "דאחילו", "עלוהי", "יומא", "רבא", "דשבתא", "אמר", "רבא", "בר", "רב", "שילא", "וקדישא", "רבא", "יתקרי"]

def words : List String := paragraph9 ++ paragraph10
abbrev diesOnShabbat (bornOnShabbat shabbatDesecratedForHim : Bool) := bornOnShabbat && shabbatDesecratedForHim

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 62).take 3 = ["בר", "יצחק", "חזרן"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 79).take 4 = ["רבא", "בר", "רב", "שילא"]) else
  false

theorem textualCase (waters plants lights : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 26).take 6 = ["האי", "מאן", "דבארבעה", "בשבא", "יהי", "גבר"]) ∧
    (waters = 2 → plants = 3 → lights = 4 → waters < plants ∧ plants < lights ∧ lights - waters = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 66).take 6 = ["האי", "מאן", "דבשבתא", "יהי", "בשבתא", "ימות"]) ∧
    (diesOnShabbat b d = true ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.BornOnTheDayOfLights
