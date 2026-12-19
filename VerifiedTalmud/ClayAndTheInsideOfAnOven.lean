import VerifiedTalmud.Catalog
/-! 3b:6, 3b:7–8. Rabbi Elazar gives a textual limit to the inference in Rav’s case. The question presses Rabbi Eliezer with a comparable limit for the oven. Only a relevant exclusion defeats an otherwise accepted inference in this test. The answer assigns the word to food enclosed in clay. Hold the source of impurity fixed. Entry into the airspace suffices even where clay blocks contact. The Rabbis accept that rule without this word. -/
namespace Talmud.ClayAndTheInsideOfAnOven
open Catalog

def paragraph6 : List String := ["אלמא", "אתא", "קרא", "אפקיה", "מקל", "וחומר", "הכא", "נמי", "ליתי", "תוכו", "לפקיה", "מק\"ו"]
def paragraph7 : List String := ["האי", "תוכו", "מיבעי", "ליה", "לאוכלין", "שגיבלן", "בטיט", "והכניסן", "לאויר", "תנור", "סד\"א", "הואיל", "ובנגיעה", "לא", "מטמא", "באוירו", "נמי", "לא", "מטמו", "[קמ\"ל]"]
def paragraph8 : List String := ["ורבנן", "הנך", "לא", "צריכי", "קרא:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context3bp3 : List String := ["ר'", "אליעזר", "קל", "וחומר", "קאמר"]
def context3bp5 : List String := ["אלא", "טעמא", "דרב", "כרבי", "אלעזר", "דאמר", "רבי", "אלעזר", "מאי", "טעמא", "דרב", "(ויקרא", "כב,", "טו)", "ולא", "יחללו", "את", "קדשי", "בני", "ישראל", "את", "אשר", "ירימו", "לה'", "קדשים", "מחללין", "קדשים", "ואין", "חולין", "מחללין", "קדשים"]
def overruled (inference verse : Bool) := inference && !verse
def affected (air clay : Bool) := air || !clay
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context3bp3.drop 0).take 5 = ["ר'", "אליעזר", "קל", "וחומר", "קאמר"]) else
  if p = «rav» then decide ((context3bp5.drop 1).take 2 = ["טעמא", "דרב"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context3bp5.drop 5).take 3 = ["דאמר", "רבי", "אלעזר"]) else
  false

theorem challenge (inference : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 6 = ["הכא", "נמי", "ליתי", "תוכו", "לפקיה", "מק\"ו"]) ∧
    (overruled inference false = inference ∧ overruled inference true = false) := by
  refine ⟨by decide, ?_⟩
  cases inference <;> decide

theorem differentUse (clay : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 3 = ["לאוכלין", "שגיבלן", "בטיט"] ∧
     (words.drop 33).take 4 = ["הנך", "לא", "צריכי", "קרא:"]) ∧
    (affected true clay = true ∧ affected false clay = !clay) := by
  refine ⟨by decide, ?_⟩
  cases clay <;> decide

end Talmud.ClayAndTheInsideOfAnOven
