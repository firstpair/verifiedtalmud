import VerifiedTalmud.Catalog
/-! 61b:10–12. He owned two fields of that name and, in Rav Ashi’s ruling, sold one. The unqualified plural is read as its minimum, two. -/
namespace Talmud.FieldsCalledHiyya
open Catalog

def paragraph10 : List String := ["כמאן", "אזלא", "הא", "דאמר", "רב", "מרי", "(בריה)", "דבת", "שמואל", "(בר", "שילת)", "משמיה", "דאביי", "האי", "מאן", "דמזבני", "ליה", "מידי", "לחבריה", "צריך", "למכתב", "ליה", "לא", "שיירית", "בזביני", "אלין", "קדמי", "כלום", "כמאן", "כרב", "נחמן", "אמר", "רבה", "בר", "אבוה"]
def paragraph11 : List String := ["ההוא", "דא\"ל", "לחבריה", "ארעא", "דבי", "חייא", "מזבננא", "לך", "הואי", "ליה", "תרתי", "ארעתא", "דהוה", "מתקרין", "דבי", "חייא", "אמר", "רב", "אשי", "חדא", "אמר", "ליה", "תרתי", "לא", "א\"ל"]
def paragraph12 : List String := ["ואי", "א\"ל", "ארעתא", "סתמא", "מיעוט", "ארעתא", "שתים", "ואי", "א\"ל", "כל", "ארעתא", "כל", "ארעתא", "דאית", "ליה", "לבר", "מבוסתני", "ופרדיסי", "ואי", "א\"ל", "זיהרא", "אפילו", "בי", "בוסתני", "ופרדיסי", "לבר", "מבתי", "ועבדי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 2 = ["משמיה", "דאביי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 2 = ["כרב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 32).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-ashi» then decide ((words.drop 52).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (o s : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 54).take 5 = ["חדא", "אמר", "ליה", "תרתי", "לא"]) ∧
    (o = 2 → s = 1 → s < o) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 62).take 5 = ["ארעתא", "סתמא", "מיעוט", "ארעתא", "שתים"]) ∧
    (n = 2 → 1 < n ∧ n < 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FieldsCalledHiyya
