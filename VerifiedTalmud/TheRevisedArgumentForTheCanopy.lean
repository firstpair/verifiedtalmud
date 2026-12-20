import VerifiedTalmud.Catalog
/-! 5a:18, 5a:19. Ulla describes eligibility by Torah law. The risk of sharing with siblings adds a separate barrier. When that barrier is present, observed nonconsumption cannot distinguish the two underlying eligibility states. Rav Huna’s revised comparison uses completion rather than consumption of teruma. Given the two facts about money and the canopy, the conclusion still turns on accepting the inference. The next objection points to redemption with money. -/
namespace Talmud.TheRevisedArgumentForTheCanopy
open Catalog

def paragraph18 : List String := ["ומה", "טעם", "אמרו", "אינה", "אוכלת", "גזירה", "שמא", "ימזגו", "לה", "כוס", "בבית", "אביה", "ותשקנו", "לאחיה", "ולאחותיה"]
def paragraph19 : List String := ["אלא", "פריך", "הכי", "ומה", "כסף", "שאינו", "גומר", "קונה"]
def context5ap17 : List String := ["וכסף", "אינו", "מאכיל", "והאמר", "עולא", "דבר", "תורה", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "שנאמר", "(ויקרא", "כב,", "יא)", "וכהן", "כי", "יקנה", "נפש", "קנין", "כספו", "והאי", "קנין", "כספו", "הוא"]
def context5ap16 : List String := ["אמר", "רב", "הונא", "חופה", "קונה", "מקל", "וחומר", "ומה", "כסף", "שאינו", "מאכיל", "בתרומה", "קונה", "חופה", "שמאכלת", "בתרומה", "אינו", "דין", "שתקנה"]
def context5bp1 : List String := ["חופה", "שגומרת", "אינו", "דין", "שתקנה", "מה", "לכסף", "שכן", "פודין", "בו", "הקדשות", "ומעשר", "שני", "ביאה", "תוכיח"]
def words : List String := paragraph18 ++ paragraph19

def actuallyEats (entitled risk : Bool) := entitled && !risk
def establishes (lesserAcquires strongerCompletes acceptInference : Bool) :=
  lesserAcquires && strongerCompletes && acceptInference

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context5ap17.drop 3).take 2 = ["והאמר", "עולא"]) else
  if p = «rav-huna» then decide ((context5ap16.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem risk (r : Bool) :
    (inPassage «ulla» = true ∧
     (context5ap17.drop 7).take 5 = ["ארוסה", "בת", "ישראל", "אוכלת", "בתרומה"] ∧
     (words.drop 5).take 10 = ["גזירה", "שמא", "ימזגו", "לה", "כוס", "בבית", "אביה", "ותשקנו", "לאחיה", "ולאחותיה"]) ∧
    (actuallyEats true r = actuallyEats false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem revision (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (context5bp1.drop 0).take 5 = ["חופה", "שגומרת", "אינו", "דין", "שתקנה"] ∧
     (context5bp1.drop 5).take 8 = ["מה", "לכסף", "שכן", "פודין", "בו", "הקדשות", "ומעשר", "שני"] ∧
     (words.drop 15).take 8 = ["אלא", "פריך", "הכי", "ומה", "כסף", "שאינו", "גומר", "קונה"]) ∧
    (establishes true true a = a ∧ establishes false true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheRevisedArgumentForTheCanopy
