import VerifiedTalmud.Catalog
/-! 5b:11–12. Rav Huna and Rav Naḥman’s distinction is challenged by the shared word hu. Under the reply, identical wording forces equal outcomes only if its attachment to an essential stage also agrees. Model the necessity of burning for validity. The cited baraita accepts an offering even without burning, removing the stage premise for this inference about intent. -/
namespace Talmud.AfterTheBurningInTheGuiltOffering
open Catalog

def paragraph11 : List String := ["אשם", "נמי", "כתיב", "ביה", "הוא"]
def paragraph12 : List String := ["ההוא", "לאחר", "הקטרת", "אימורים", "הוא", "דכתיב", "כדתניא", "אבל", "אשם", "לא", "נאמר", "בו", "הוא", "אלא", "לאחר", "הקטרת", "אימורין", "והוא", "עצמו", "אם", "לא", "הקטירו", "אימורין", "כשר"]

def words : List String := paragraph11 ++ paragraph12
def context5bp8 : List String := ["יתיב", "רב", "הונא", "ורב", "נחמן", "ויתיב", "רב", "ששת", "גבייהו", "ויתבי", "וקאמרי", "קשיא", "ליה", "לריש", "לקיש", "אשם", "דלא", "אתי", "לאחר", "מיתה", "לימא", "ליה", "ר\"א", "אשם", "נמי", "אתי", "לאחר", "מיתה"]
def context5bp10 : List String := ["חטאת", "אף", "ע\"ג", "דקרבה", "מותרה", "מיעט", "רחמנא", "הוא"]
def excludes (term essential : Bool) := term && essential
def valid (done mandatory : Bool) := done || !mandatory
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context5bp8.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context5bp8.drop 3).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (sinStage guiltStage : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["אשם", "נמי", "כתיב", "ביה", "הוא"]) ∧
    (((context5bp10.drop 0).take 8 = ["חטאת", "אף", "ע\"ג", "דקרבה", "מותרה", "מיעט", "רחמנא", "הוא"]) ∧ (excludes true sinStage = excludes true guiltStage ↔ sinStage = guiltStage)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sinStage <;> cases guiltStage <;> decide

theorem consequence (mandatory : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["ההוא", "לאחר", "הקטרת", "אימורים", "הוא", "דכתיב"] ∧
     (words.drop 22).take 7 = ["והוא", "עצמו", "אם", "לא", "הקטירו", "אימורין", "כשר"]) ∧
    (((context5bp10.drop 0).take 8 = ["חטאת", "אף", "ע\"ג", "דקרבה", "מותרה", "מיעט", "רחמנא", "הוא"]) ∧ (valid false mandatory = true ↔ excludes true mandatory = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mandatory <;> decide

end Talmud.AfterTheBurningInTheGuiltOffering
