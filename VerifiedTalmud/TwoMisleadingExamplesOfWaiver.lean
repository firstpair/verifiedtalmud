import VerifiedTalmud.Catalog
/-! 67a:1–4. The test asks whether a case isolates mistaken waiver. A buyer unaware of the overcharge never knowingly gives up a claim. The benefit of being regarded as married supplies an independent reason for consent, so this case does not settle the disputed rule. -/
namespace Talmud.TwoMisleadingExamplesOfWaiver
open Catalog

def paragraph1 : List String := ["הוה", "יתיבנא", "קמיה", "דרב", "נחמן", "ובעי", "לאותביה", "אונאה", "ואודיק", "חזיתן", "איילונית", "והרי", "אונאה", "דמחילה", "בטעות", "היא", "ולא", "הויא", "מחילה", "ואודיק", "חזיתן", "איילונית", "הרי", "איילונית", "דמחילה", "בטעות", "היא", "והויא", "מחילה"]
def paragraph2 : List String := ["דתנן", "הממאנת", "והשנייה", "והאיילונית", "אין", "להן", "לא", "כתובה", "ולא", "פירות", "ולא", "מזונות", "ולא", "בלאות"]
def paragraph3 : List String := ["ולא", "היא", "לא", "אונאה", "הויא", "תיובתיה", "ולא", "איילונית", "מסייע", "ליה"]
def paragraph4 : List String := ["לא", "אונאה", "תיובתיה", "דלא", "ידע", "דאיתיה", "אונאה", "דמחיל", "גביה", "ולא", "איילונית", "מסייע", "ליה", "דניחא", "לה", "דתיפוק", "עלה", "שמא", "דאישות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev test228 (aware independentReason : Bool) := aware && !independentReason

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 8 = ["והרי", "אונאה", "דמחילה", "בטעות", "היא", "ולא", "הויא", "מחילה"] ∧
     (words.drop 45).take 4 = ["לא", "אונאה", "הויא", "תיובתיה"] ∧
     (words.drop 56).take 4 = ["דלא", "ידע", "דאיתיה", "אונאה"]) ∧
    (test228 false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 62).take 10 = ["ולא", "איילונית", "מסייע", "ליה", "דניחא", "לה", "דתיפוק", "עלה", "שמא", "דאישות"]) ∧
    (test228 a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoMisleadingExamplesOfWaiver
