import VerifiedTalmud.Catalog
/-! 32a:10–12. A true flag marks a deliberate designation of the wrong animal. The cited rule sanctifies the three animals only when they were named in error. The model records only the premises of Rav Shimi bar Ashi’s inference: tithe is sanctified in error and not by intent, while consecration is sanctified by intent. The inference itself, that consecration in error is also sanctified, is the conclusion he draws and is not encoded. -/
namespace Talmud.TitheErrorAFortiori
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "לדידך", "דאמרת", "טעותו", "ולא", "כוונתו", "דקאמרי", "בית", "שמאי", "לבית", "הלל", "אי", "אתם", "מודים", "שאילו", "קרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי", "ששלשתן", "מקודשין", "ואישתיקו", "בית", "הלל"]
def paragraph11 : List String := ["לימרו", "להון", "מה", "למעשר", "שכן", "אינו", "קדוש", "בכוונה"]
def paragraph12 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "היינו", "טעמא", "דלא", "אמרי", "להון", "דק\"ו", "הוא", "מה", "מעשר", "שאינו", "קדוש", "בכוונה", "קדוש", "בטעות", "הקדש", "שקדוש", "בכוונה", "לא", "כל", "שכן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev titheHoly (intended : Bool) := !intended
abbrev consecrationHoly (intended : Bool) := intended

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["נחמן"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 42).take 3 = ["שימי", "בר", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 19).take 10 = ["קרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי", "ששלשתן", "מקודשין"]) ∧
    (titheHoly i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 52).take 13 = ["מה", "מעשר", "שאינו", "קדוש", "בכוונה", "קדוש", "בטעות", "הקדש", "שקדוש", "בכוונה", "לא", "כל", "שכן"]) ∧
    (titheHoly i ≠ consecrationHoly i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TitheErrorAFortiori
