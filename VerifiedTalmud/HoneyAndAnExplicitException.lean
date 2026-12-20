import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:10, 7b:20. The preceding baraita departs from Rabbi Yaakov on which honey may be eaten. Its susceptibility to food impurity is a distinct issue. Intention supplies the missing basis for the specially named honey, while ordinary hive honey qualifies already. Following Rav Ashi’s use of a generalization about fish, the baraita adds other categories. Treat the bat solely as the exception stated by the text. This is a logical reading of an ancient classification, with no claim about actual reproduction. -/
namespace Talmud.HoneyAndAnExplicitException
open Catalog

def paragraph10 : List String := ["טהור", "אלמא", "בעי", "מחשבה", "תניא", "נמי", "הכי", "דבש", "בכוורתו", "מטמא", "טומאת", "אוכלין", "שלא", "במחשבה"]
def paragraph20 : List String := ["ת\"ר", "דג", "טמא", "משריץ", "דג", "טהור", "מטיל", "ביצים", "כל", "המוליד", "מניק", "וכל", "המטיל", "ביצים", "מלקט", "חוץ", "מעטלף", "שאף", "על", "פי", "שמטיל", "ביצים", "מניק"]
def context7bp9 : List String := ["כמאן", "אזלא", "הא", "דתניא", "דבש", "הגזין", "והצירעין", "טהור", "ומותר", "באכילה", "דלא", "כרבי", "יעקב"]
def context7bp19 : List String := ["רב", "אשי", "אמר", "רוב", "דגים", "במינן", "משריצין", "וכמי", "שבלע", "לפנינו", "דמי:"]
def words : List String := paragraph10 ++ paragraph20

def food (ordinary intended : Bool) := ordinary || intended
def textNurses (live exceptionCase : Bool) := live || exceptionCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-honey» then decide ((context7bp9.drop 10).take 3 = ["דלא", "כרבי", "יעקב"]) else
  if p = «rav-ashi» then decide ((context7bp19.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem intention (ordinary : Bool) :
    (inPassage «rabbi-yaakov-honey» = true ∧
     (context7bp9.drop 4).take 6 = ["דבש", "הגזין", "והצירעין", "טהור", "ומותר", "באכילה"] ∧
     (words.drop 0).take 4 = ["טהור", "אלמא", "בעי", "מחשבה"] ∧
     (words.drop 7).take 7 = ["דבש", "בכוורתו", "מטמא", "טומאת", "אוכלין", "שלא", "במחשבה"]) ∧
    (food ordinary true ≠ food ordinary false ↔ ordinary = false) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

theorem exception (live : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 7 = ["דג", "טמא", "משריץ", "דג", "טהור", "מטיל", "ביצים"] ∧
     (words.drop 29).take 8 = ["חוץ", "מעטלף", "שאף", "על", "פי", "שמטיל", "ביצים", "מניק"]) ∧
    (textNurses live true ≠ textNurses live false ↔ live = false) := by
  refine ⟨by decide, ?_⟩
  cases live <;> decide

end Talmud.HoneyAndAnExplicitException
