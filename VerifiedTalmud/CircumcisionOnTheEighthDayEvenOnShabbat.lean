import VerifiedTalmud.Catalog
/-! 132a:22–24. The flags mark that it is the eighth day and that the day is Shabbat. The baraita, in accordance with Rabbi Yoḥanan and not Rav Aḥa bar Ya’akov, permits it on Shabbat only on the eighth day. The flags mark a labor done on Shabbat and that it is circumcision. The death penalty applies to other labors; circumcision overrides Shabbat. -/
namespace Talmud.CircumcisionOnTheEighthDayEvenOnShabbat
open Catalog

def paragraph22 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "ודלא", "כרב", "אחא", "בר", "יעקב", "שמיני", "ימול", "אפילו", "בשבת", "ומה", "אני", "מקיים", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממילה", "או", "אינו", "אלא", "אפי'", "מילה", "ומה", "אני", "מקיים", "שמיני", "ימול", "חוץ", "משבת", "ת\"ל", "ביום", "אפילו", "בשבת"]
def paragraph23 : List String := ["אמר", "רבא", "האי", "תנא", "מעיקרא", "מאי", "קא", "ניחא", "ליה", "ולבסוף", "מאי", "קא", "קשיא", "ליה"]
def paragraph24 : List String := ["הכי", "קאמר", "שמיני", "ימול", "אפילו", "בשבת", "ומה", "אני", "מקיים", "מחלליה", "מות", "יומת", "בשאר", "מלאכו'", "חוץ", "ממילה", "אבל", "מילה", "דחיא"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev permittedOnShabbat (eighthDay isShabbat : Bool) : Bool := eighthDay || !isShabbat
abbrev deathPenalty (labor circumcision : Bool) : Bool := labor && !circumcision

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 5).take 4 = ["כרב", "אחא", "בר", "יעקב"]) else
  if p = «rava» then decide ((words.drop 42).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["שמיני", "ימול", "אפילו", "בשבת"]) ∧
    (permittedOnShabbat e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 72).take 3 = ["אבל", "מילה", "דחיא"]) ∧
    (deathPenalty l c = true ↔ l = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.CircumcisionOnTheEighthDayEvenOnShabbat
