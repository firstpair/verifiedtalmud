import VerifiedTalmud.Catalog
/-! 31b:5–6, 31b:7, 31b:8, 31b:21. Vary Rabbi Yehuda’s extension to offspring while retaining the original offering and excluding a substitute. Restriction to the original makes this dispute immaterial. In Rabbi Abbahu’s reading, allow payment from the maintenance fund, excluding altar offerings. Keep distinct the availability of a sacred resource and using it for construction. Follow Ḥiyya bar Abba’s report from Rabbi Yoḥanan. A default sending all unspecified gifts to upkeep conflicts with any rule routing an eligible item to the altar itself. Use Rav Pappa’s examples of unfit products. Both views exclude liability here for altar property. The contrasting upkeep examples remain liable. -/
namespace Talmud.PrimaryOfferingsAndTheirGrowth
open Catalog

def paragraph5 : List String := ["והרי", "תמורה", "עצמה", "דקדשי", "מזבח", "ותנן", "אין", "תמורה", "עושה", "תמורה", "כי", "קתני", "אעיקר", "זיבחא"]
def paragraph6 : List String := ["השתא", "דאתית", "להכי", "אפי'", "תימא", "רבנן", "כי", "קתני", "אעיקר", "זיבחא"]
def paragraph7 : List String := ["ואין", "נותנין", "מהן", "לאומנין", "כו'", "הא", "קדשי", "בדק", "הבית", "נותנין", "א\"ר", "אבהו", "דאמר", "קרא", "(שמות", "כה,", "ח)", "ועשו", "לי", "משלי"]
def paragraph8 : List String := ["יש", "בקדשי", "בדק", "הבית", "כו'", "אמר", "מר", "סתם", "הקדשות", "לבדק", "הבית", "וחל", "על", "הכל", "מאן", "תנא", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "דלא", "כר'", "יהושע"]
def paragraph21 : List String := ["ואפילו", "למאן", "דאמר", "מועלין", "בגידולי", "מזבח", "ה\"מ", "גידולין", "דחזו", "למזבח", "אבל", "גידולין", "דלא", "חזו", "למזבח", "אין", "מועלין", "בהן"]
def context31bp4 : List String := ["והרי", "ולד", "קדשי", "מזבח", "הוא", "ותנן", "אין", "הולד", "עושה", "תמורה", "הא", "מני", "ר'", "יהודה", "היא", "דאמר", "ולד", "עושה", "תמורה"]
def context31bp19 : List String := ["ומועלין", "בגידוליהן", "לאתויי", "מאי", "אמר", "רב", "פפא", "לאתויי", "(בקדושת", "מזבח)", "חלב", "המוקדשין", "וביצי", "תורין"]
def context31bp20 : List String := ["כדתניא", "חלב", "המוקדשין", "וביצי", "תורין", "לא", "נהנין", "ולא", "מועלין", "בד\"א", "בקדשי", "מזבח", "אבל", "בקדשי", "בדק", "הבית", "הקדיש", "תרנגולת", "מועלין", "בביצתה", "חמורה", "מועלין", "בחלבה"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph21

def produces (original offspring admitsYoung : Bool) :=
  original || (offspring && admitsYoung)
def liable (maintenance fit includesGrowth : Bool) :=
  maintenance || (fit && includesGrowth)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context31bp4.drop 13).take 2 = ["יהודה", "היא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 35).take 1 = ["אבהו"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 61).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 65).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 68).take 1 = ["יהושע"]) else
  if p = «rav-pappa» then decide ((context31bp19.drop 4).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem scopeOfTheList (view : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["אין", "תמורה", "עושה", "תמורה"] ∧
     (words.drop 17).take 7 = ["אפי'", "תימא", "רבנן", "כי", "קתני", "אעיקר", "זיבחא"]) ∧
    (produces true false view = true ∧ produces false false view = false ∧ produces false true view = view) := by
  refine ⟨by decide, ?_⟩
  cases view <;> decide

theorem artisanPay (resource maintenance : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 29).take 5 = ["הא", "קדשי", "בדק", "הבית", "נותנין"]) ∧
    ((resource && maintenance) ≠ resource ↔ resource = true ∧ maintenance = false) := by
  refine ⟨by decide, ?_⟩
  cases resource <;> cases maintenance <;> decide

theorem unspecifiedDedication (unspecified direct : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 51).take 7 = ["סתם", "הקדשות", "לבדק", "הבית", "וחל", "על", "הכל"]) ∧
    ((unspecified && !direct) ≠ unspecified ↔ unspecified = true ∧ direct = true) := by
  refine ⟨by decide, ?_⟩
  cases unspecified <;> cases direct <;> decide

theorem ineligibleGrowth (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context31bp20.drop 1).take 4 = ["חלב", "המוקדשין", "וביצי", "תורין"] ∧
     (words.drop 79).take 8 = ["אבל", "גידולין", "דלא", "חזו", "למזבח", "אין", "מועלין", "בהן"]) ∧
    (liable false false v = false ∧ liable true false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PrimaryOfferingsAndTheirGrowth
