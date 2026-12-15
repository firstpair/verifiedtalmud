import VerifiedTalmud.Catalog
/-! 63a:1–4. Fix an offering made before the later event. Model only her authority to dedicate, with no independent basis of ownership. Need activates acquisition from now under the final proposed wording. -/
namespace Talmud.ConditionalAcquisitionBeforeTheOffering
open Catalog

def paragraph1 : List String := ["ליחול", "עלה", "איסור", "אתנן", "למפרע", "אמר", "רבי", "אליעזר", "כשקדמה", "והקריבתו"]
def paragraph2 : List String := ["ה\"ד", "אי", "דאמר", "לה", "קני", "ליך", "מעכשיו", "פשיטא", "דשרי", "דהא", "ליתיה", "בשעת", "ביאה", "ומתנה", "בעלמא", "הוא", "דיהיב", "לה"]
def paragraph3 : List String := ["ואי", "דלא", "אמר", "לה", "קני", "ליך", "מעכשיו", "היכי", "מצי", "מקרבה", "(ויקרא", "כז,", "יד)", "ואיש", "כי", "יקדיש", "את", "ביתו", "קדש", "אמר", "רחמנא", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]
def paragraph4 : List String := ["אלא", "דאמר", "לה", "להוי", "גביך", "עד", "שעת", "ביאה", "ואי", "מיצטריך", "ליך", "קני", "מעכשיו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev canDedicate (immediate conditional need : Bool) := immediate || (conditional && need)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 5 = ["אמר", "רבי", "אליעזר", "כשקדמה", "והקריבתו"] ∧
     (words.drop 11).take 6 = ["אי", "דאמר", "לה", "קני", "ליך", "מעכשיו"] ∧
     (words.drop 49).take 6 = ["מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]) ∧
    (canDedicate false false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 58).take 10 = ["להוי", "גביך", "עד", "שעת", "ביאה", "ואי", "מיצטריך", "ליך", "קני", "מעכשיו"]) ∧
    (canDedicate false true n = canDedicate true false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ConditionalAcquisitionBeforeTheOffering
