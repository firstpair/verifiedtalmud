import VerifiedTalmud.Catalog
/-! 12a:8–9, 12a:12, 12a:13, 12a:14–15. In the comparison with Rabbi Shimon hold eventual fitness fixed. Model the Rabbis’ alternative basis of redemption for the animal, absent for these birds. Its effect is visible only before present fitness. Rav Ḥisda asks how sanctity could disappear. The bird past its time illustrates a formerly fit case where Torah misuse no longer follows. Without redemption the change in fitness alone suffices in this test. Distinguish continuing an older liability from starting one with no preceding liable stage. Set the late rabbinic status to true and test for any earlier foothold. The two-stage comparison begins after sacrifice. Rav’s case on the next side supplies an earlier liable stage for blood drawn from a living consecrated animal, defeating the proposed absence throughout. -/
namespace Talmud.TheEarlierStatusOfTheBlood
open Catalog

def paragraph8 : List String := ["אלא", "רבנן", "מאי", "שנא", "ממחוסר", "זמן"]
def paragraph9 : List String := ["אמרי", "מחוסר", "זמן", "מידי", "דהוה", "אבעל", "מום", "דבר", "פדיון", "הוא", "אבל", "הני", "עופות", "כיון", "דאין", "מום", "פוסל", "בעופות", "אין", "לעופות", "פדיון"]
def paragraph12 : List String := ["א\"ל", "תיקשי", "מתניתין", "תורין", "שלא", "הגיע", "זמנן", "ובני", "יונה", "שעבר", "זמנן", "לא", "נהנין", "ולא", "מועלין", "הכא", "נמי", "נימא", "קדושה", "שבהן", "להיכן", "הלכה"]
def paragraph13 : List String := ["א\"ל", "מודינא", "לך", "דאיכא", "מעילה", "מדרבנן", "וקשיא", "לי", "מי", "איכא", "מידי", "דמעיקרא", "לא", "אית", "ביה", "מעילה", "ולבסוף", "אית", "ביה", "מעילה"]
def paragraph14 : List String := ["ולא", "והא", "איכא", "דם", "דמעיקרא", "לית", "בה", "מעילה", "ולבסוף", "אית", "בה", "מעילה", "דתנן", "דם", "בתחלה", "אין", "מועלין", "בו", "יצא", "לנחל", "קדרון", "מועלין", "בו"]
def paragraph15 : List String := ["אמרי", "התם", "נמי", "איכא", "מעילה", "מעיקרא"]
def context12ap7 : List String := ["גמ׳", "בשלמא", "ר'", "שמעון", "כדקתני", "טעמא", "שהיה", "ר\"ש", "אומר", "כל", "הראוי", "לאחר", "זמן", "והקדישו", "בתוך", "זמנו", "הרי", "הוא", "בלא", "תעשה", "ואין", "בו", "כרת"]
def context12ap10 : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה"]
def context12ap11 : List String := ["יתיב", "עולא", "וקאמר", "להא", "שמעתא", "א\"ל", "רב", "חסדא", "מאן", "שמע", "לך", "ולר'", "יוחנן", "רבך", "[וכי]", "קדושה", "שבהן", "להיכן", "הלכה"]
def context12bp1 : List String := ["דאמר", "רב", "המקיז", "דם", "לבהמת", "קדשים", "אסור", "בהנאה", "ומועלין", "בו"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def available (fitNow redeemable : Bool) := fitNow || redeemable
def unprecedented (early middle late : Bool) := !early && !middle && late

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context12ap7.drop 6).take 3 = ["שהיה", "ר\"ש", "אומר"]) else
  if p = «ulla» then decide ((context12ap10.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context12ap10.drop 3).take 3 = ["יוחנן", "קדשים", "שמתו"]) else
  if p = «rav-chisda» then decide ((context12ap11.drop 6).take 2 = ["רב", "חסדא"]) else
  if p = «rav» then decide ((context12bp1.drop 0).take 4 = ["דאמר", "רב", "המקיז", "דם"]) else
  false

theorem earlyConsecration (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["אלא", "רבנן", "מאי", "שנא", "ממחוסר", "זמן"] ∧
     (words.drop 13).take 14 = ["דבר", "פדיון", "הוא", "אבל", "הני", "עופות", "כיון", "דאין", "מום", "פוסל", "בעופות", "אין", "לעופות", "פדיון"]) ∧
    (available f true ≠ available f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem lossOfFitness (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (context12ap10.drop 6).take 5 = ["יצאו", "מידי", "מעילה", "דבר", "תורה"] ∧
     (context12ap11.drop 15).take 4 = ["קדושה", "שבהן", "להיכן", "הלכה"] ∧
     (words.drop 30).take 8 = ["תורין", "שלא", "הגיע", "זמנן", "ובני", "יונה", "שעבר", "זמנן"] ∧
     (words.drop 45).take 4 = ["קדושה", "שבהן", "להיכן", "הלכה"]) ∧
    (available true r ≠ available false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem freshLiability (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 50).take 5 = ["מודינא", "לך", "דאיכא", "מעילה", "מדרבנן"] ∧
     (words.drop 60).take 9 = ["דמעיקרא", "לא", "אית", "ביה", "מעילה", "ולבסוף", "אית", "ביה", "מעילה"]) ∧
    (unprecedented a b true = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem threeStages (early : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (context12bp1.drop 4).take 6 = ["לבהמת", "קדשים", "אסור", "בהנאה", "ומועלין", "בו"] ∧
     (words.drop 82).take 10 = ["דם", "בתחלה", "אין", "מועלין", "בו", "יצא", "לנחל", "קדרון", "מועלין", "בו"] ∧
     (words.drop 93).take 5 = ["התם", "נמי", "איכא", "מעילה", "מעיקרא"]) ∧
    (unprecedented early false true ≠ unprecedented false false true ↔ early = true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

end Talmud.TheEarlierStatusOfTheBlood
