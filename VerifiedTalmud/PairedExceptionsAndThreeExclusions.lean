import VerifiedTalmud.Catalog
/-! 46a:7, 46a:10, 46a:11–12, 46a:13–14. Under the principle that two exceptional verses do not supply a general rule, require both examples for this response in the discussion of Rabbi Yoḥanan’s reading of blood. Under Rabbi Dosa’s permission for ordinary priestly reuse, switch the second example to the heifer whose neck is broken. The same two-example test can now apply. For each verse distinguish a general willingness to extend from an explicit restrictive term. Both terms in the reply close this path of generalization. List the three uses in order. The next answer explains the absence of a fourth by blood’s role as itself permitting other items. -/
namespace Talmud.PairedExceptionsAndThreeExclusions
open Catalog

def paragraph7 : List String := ["משום", "דהוי", "תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph10 : List String := ["משום", "דהוי", "תרומת", "הדשן", "ועגלה", "ערופה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph11 : List String := ["הניחא", "למאן", "דאמר", "אין", "מלמדין", "אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר"]
def paragraph12 : List String := ["תרי", "מיעוטי", "כתיבי", "הכא", "כתיב", "(דברים", "כא,", "ו)", "הערופה", "והתם", "כתיב", "(ויקרא", "ו,", "ג)", "ושמו"]
def paragraph13 : List String := ["ותלתא", "קראי", "בדם", "למה", "לי"]
def paragraph14 : List String := ["למעוטי", "ממעילה", "מנותר", "ומטומאה"]
def context46ap4 : List String := ["רבי", "יוחנן", "אמר", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "הוא", "הוא", "לפני", "כפרה", "כלאחר", "כפרה", "מה", "אחר", "כפרה", "אין", "בו", "מעילה", "אף", "לפני", "כפרה", "אין", "בו", "מעילה"]
def context46ap9 : List String := ["אלא", "לרבי", "דוסא", "דאמר", "מותרות", "הן", "לכהן", "הדיוט", "ובלבד", "שלא", "ישתמש", "בהן", "ליה\"כ", "אחר", "מאי", "איכא", "למימר"]
def context46ap5 : List String := ["אימא", "לאחר", "כפרה", "כלפני", "כפרה", "מה", "לפני", "כפרה", "יש", "בו", "מעילה", "אף", "לאחר", "כפרה", "יש", "בו", "מעילה", "אין", "לך", "דבר", "שנעשית", "מצותו", "ומועלין", "בו"]
def context46ap15 : List String := ["אבל", "פיגול", "לא", "צריך", "קרא", "דתנן", "כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליו", "משום", "פיגול", "ודם", "גופיה", "מתיר", "הוא"]
def words : List String := paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def blocking (ashes secondExample : Bool) := ashes && secondExample
def extendRule (pairsTeach excluded : Bool) := pairsTeach && !excluded
def exclusions := ["misuse", "leftover", "impurity"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context46ap4.drop 0).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-dosa» then decide ((context46ap9.drop 1).take 2 = ["לרבי", "דוסא"]) else
  false

theorem garmentsAndAshes (a g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context46ap5.drop 17).take 7 = ["אין", "לך", "דבר", "שנעשית", "מצותו", "ומועלין", "בו"] ∧
     (words.drop 2).take 4 = ["תרומת", "הדשן", "ובגדי", "כהונה"] ∧
     (words.drop 15).take 2 = ["אין", "מלמדין"]) ∧
    (blocking a g = false ↔ a = false ∨ g = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

theorem replacementPair (a heifer : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (context46ap9.drop 4).take 4 = ["מותרות", "הן", "לכהן", "הדיוט"] ∧
     (words.drop 19).take 4 = ["תרומת", "הדשן", "ועגלה", "ערופה"] ∧
     (words.drop 32).take 2 = ["אין", "מלמדין"]) ∧
    (blocking a false ≠ blocking a heifer ↔ a = true ∧ heifer = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases heifer <;> decide

theorem expressLimits (term : Bool) :
    ((words.drop 40).take 3 = ["למאן", "דאמר", "מלמדין"] ∧
     (words.drop 46).take 3 = ["תרי", "מיעוטי", "כתיבי"] ∧
     (words.drop 54).take 3 = ["הערופה", "והתם", "כתיב"]) ∧
    (extendRule true term ≠ extendRule false term ↔ term = false) := by
  refine ⟨by decide, ?_⟩
  cases term <;> decide

theorem threeAndNoFourth :
    ((context46ap15.drop 18).take 4 = ["ודם", "גופיה", "מתיר", "הוא"] ∧
     (words.drop 61).take 5 = ["ותלתא", "קראי", "בדם", "למה", "לי"] ∧
     (words.drop 66).take 4 = ["למעוטי", "ממעילה", "מנותר", "ומטומאה"]) ∧
    (exclusions.length = 3 ∧ exclusions.Nodup ∧ "piggul" ∉ exclusions) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PairedExceptionsAndThreeExclusions
