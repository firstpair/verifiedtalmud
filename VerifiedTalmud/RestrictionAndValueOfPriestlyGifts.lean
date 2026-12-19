import VerifiedTalmud.Catalog
/-! 58a:12–13. Consider the paired idolatry and seventh-year sources. Their limiting words prevent extending the rule even if paired verses would otherwise teach additional cases. Take Rabbi Abba’s challenge to Ulla for the priestly share. If the Israelite inherited the share from a priestly grandfather under the stated separation assumption, the outcome cannot establish a price for choosing the recipient. -/
namespace Talmud.RestrictionAndValueOfPriestlyGifts
open Catalog

def paragraph12 : List String := ["הניחא", "למאן", "דאמר", "אין", "מלמדין", "אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר", "מיעוטי", "כתיבי", "כתיב", "הכא", "(דברים", "ז,", "כו)", "כי", "חרם", "הוא", "וכתיב", "התם", "(ויקרא", "כה,", "יא)", "יובל", "היא", "היא", "אין", "מידי", "אחרינא", "לא"]
def paragraph13 : List String := ["מתני׳", "המקדש", "בתרומות", "ובמעשרות", "ובמתנות", "ובמי", "חטאת", "ובאפר", "חטאת", "הרי", "זו", "מקודשת", "ואפילו", "ישראל"]

def words : List String := paragraph12 ++ paragraph13
def context58ap14 : List String := ["גמ׳", "אמר", "עולא", "טובת", "הנאה", "אינה", "ממון", "איתיביה", "רבי", "אבא", "לעולא", "המקדש", "בתרומות", "ובמעשרות", "ובמתנות", "במי", "חטאת", "ובאפר", "פרה", "הרי", "זו", "מקודשת", "ואפילו", "ישראל"]
def context58ap9 : List String := ["עבודת", "כוכבים", "הא", "דאמרן", "שביעית", "מאי", "היא", "(ויקרא", "כה,", "יב)", "יובל", "היא", "קודש", "תהיה", "לכם", "מה", "קודש", "תופס", "את", "דמיו", "אף", "שביעית", "תופסת", "דמיה"]
def context58ap15 : List String := ["א\"ל", "הכא", "בישראל", "שנפלו", "לו", "טבלים", "מבית", "אבי", "אמו", "כהן", "וקא", "סבר", "מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]
def extendRule (pairTeaches excluded : Bool) := pairTeaches && !excluded
def property (inherited discretionValued : Bool) := inherited || discretionValued
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context58ap14.drop 1).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-abba» then decide ((context58ap14.drop 8).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (teaches : Bool) :
    ((words.drop 6).take 8 = ["למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר", "מיעוטי", "כתיבי"] ∧
     (words.drop 19).take 3 = ["כי", "חרם", "הוא"] ∧
     (words.drop 27).take 7 = ["יובל", "היא", "היא", "אין", "מידי", "אחרינא", "לא"]) ∧
    (((context58ap9.drop 0).take 7 = ["עבודת", "כוכבים", "הא", "דאמרן", "שביעית", "מאי", "היא"]) ∧ (extendRule teaches true = false ∧ (extendRule teaches false ≠ extendRule teaches true ↔ teaches = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases teaches <;> decide

theorem consequence (inherits : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 35).take 13 = ["המקדש", "בתרומות", "ובמעשרות", "ובמתנות", "ובמי", "חטאת", "ובאפר", "חטאת", "הרי", "זו", "מקודשת", "ואפילו", "ישראל"]) ∧
    (((context58ap14.drop 3).take 4 = ["טובת", "הנאה", "אינה", "ממון"] ∧ (context58ap15.drop 2).take 8 = ["בישראל", "שנפלו", "לו", "טבלים", "מבית", "אבי", "אמו", "כהן"]) ∧ (property inherits true ≠ property inherits false ↔ inherits = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases inherits <;> decide

end Talmud.RestrictionAndValueOfPriestlyGifts
