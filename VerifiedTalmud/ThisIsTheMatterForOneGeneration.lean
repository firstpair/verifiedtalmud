import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 120a:9–11. Rava derives that the rule for heiresses applied only then. Paragraph 9 notes that the daughters of Zelophehad were excepted. Rabba Zuti raises the objection to Rav Ashi; the answer is that the verse there adds “throughout their generations”. -/
namespace Talmud.ThisIsTheMatterForOneGeneration
open Catalog

def paragraph9 : List String := ["קתני", "מיהת", "באבות", "הוא", "אומר", "וכל", "בת", "יורשת", "נחלה", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "לבר", "מבנות", "צלפחד"]
def paragraph10 : List String := ["אמר", "מר", "באבות", "הוא", "אומר", "וכל", "בת", "יורשת", "נחלה", "באבות", "אין", "בבנים", "לא", "מאי", "משמע", "אמר", "רבא", "אמר", "קרא", "(במדבר", "לו,", "ו)", "זה", "הדבר", "דבר", "זה", "לא", "יהא", "נוהג", "אלא", "בדור", "זה"]
def paragraph11 : List String := ["אמר", "ליה", "רבה", "זוטי", "לרב", "אשי", "אלא", "מעתה", "(ויקרא", "יז,", "ב)", "זה", "הדבר", "דשחוטי", "חוץ", "הכי", "נמי", "דלא", "יהא", "נוהג", "אלא", "בדור", "זה", "שאני", "התם", "דכתיב", "(ויקרא", "יז,", "ז)", "לדורותם"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev onlyThatGeneration (saysThisIsTheMatter saysForGenerations : Bool) := saysThisIsTheMatter && !saysForGenerations

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 33).take 4 = ["אמר", "רבא", "אמר", "קרא"]) else
  if p = «rabbah-zuti» then decide ((words.drop 52).take 2 = ["רבה", "זוטי"]) else
  if p = «rav-ashi» then decide ((words.drop 54).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-zuti» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 3 = ["לבר", "מבנות", "צלפחד"] ∧
     (words.drop 42).take 8 = ["דבר", "זה", "לא", "יהא", "נוהג", "אלא", "בדור", "זה"]) ∧
    (onlyThatGeneration t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-zuti» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 61).take 4 = ["זה", "הדבר", "דשחוטי", "חוץ"] ∧
     (words.drop 79).take 1 = ["לדורותם"]) ∧
    (onlyThatGeneration true g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ThisIsTheMatterForOneGeneration
