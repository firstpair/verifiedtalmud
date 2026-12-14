import VerifiedTalmud.Catalog
/-! 99a:10–12. The first flag says the change raises an item in sanctity, the second that it lowers it. Moses kept the boards as boards and the pillars as pillars, so sanctity is not lowered; the coal pans of Korah’s company became the altar’s plating, so it is raised. Rabbi Aḥa bar Yaakov is taken as the catalog’s Rav Aḥa bar Yaakov. The flags record the whole tablets and the broken tablets. Both lay in the Ark, so a scholar who forgot his learning through no fault of his own is not treated with contempt. -/
namespace Talmud.RaisingAndNotLoweringSanctity
open Catalog

def paragraph10 : List String := ["ומנא", "לן", "דאין", "מורידין", "אמר", "רבי", "דאמר", "קרא", "(שמות", "מ,", "יח)", "ויקם", "משה", "את", "המשכן", "ויתן", "את", "אדניו", "וישם", "את", "קרשיו", "ויתן", "את", "בריחיו", "ויקם", "את", "עמודיו"]
def paragraph11 : List String := ["ומנלן", "דמעלין", "אמר", "רבי", "אחא", "בר", "יעקב", "דאמר", "קרא", "(במדבר", "יז,", "ג)", "את", "מחתות", "החטאים", "האלה", "בנפשותם", "ועשו", "אותם", "רקועי", "פחים", "ציפוי", "למזבח", "כי", "הקריבום", "לפני", "ה'", "ויקדשו", "ויהיו", "לאות", "לבני", "ישראל", "בתחילה", "תשמישי", "מזבח", "ועכשיו", "גופו", "של", "מזבח"]
def paragraph12 : List String := ["(דברים", "י,", "ב)", "אשר", "שברת", "ושמתם", "בארון", "תני", "רב", "יוסף", "מלמד", "שהלוחות", "ושברי", "לוחות", "מונחין", "בארון", "מכאן", "לתלמיד", "חכם", "ששכח", "תלמודו", "מחמת", "אונסו", "שאין", "נוהגין", "בו", "מנהג", "בזיון"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev changeAllowed (raises lowers : Bool) := !lowers || raises
abbrev keptInArk (wholeTablets brokenTablets : Bool) := wholeTablets || brokenTablets

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 4 = ["אמר", "רבי", "דאמר", "קרא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 29).take 5 = ["אמר", "רבי", "אחא", "בר", "יעקב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 73).take 3 = ["תני", "רב", "יוסף"]) else
  false

theorem textualCase (r l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["ומנא", "לן", "דאין", "מורידין"]) ∧
    (changeAllowed r l = false ↔ r = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

theorem consequence (w b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 77).take 5 = ["שהלוחות", "ושברי", "לוחות", "מונחין", "בארון"]) ∧
    (keptInArk w b = false ↔ w = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.RaisingAndNotLoweringSanctity
