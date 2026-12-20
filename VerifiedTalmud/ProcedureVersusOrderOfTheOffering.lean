import VerifiedTalmud.Catalog
/-! 19a:12, 19a:13. Use the two preferred sequences. A completed offering before drinking would leave exactly one of the two preferences available. Let the offering procedure be common to both opinions. In Rabbi Shimon’s reading distinguish what is preferred from the explicitly accepted reverse sequence. No inference is made about other invalidating defects. -/
namespace Talmud.ProcedureVersusOrderOfTheOffering
open Catalog

def paragraph12 : List String := ["הניף", "והגיש", "קמץ", "וכו'", "היה", "משקה", "ואחר", "כך", "מקריב", "את", "מנחתה", "הא", "אקרבה"]
def paragraph13 : List String := ["הכי", "קאמר", "סדר", "מנחות", "כיצד", "הניף", "והגיש", "קמץ", "והקטיר", "והשאר", "נאכל", "לכהנים"]
def context19ap14 : List String := ["ובהשקאה", "גופה", "פליגי", "רבי", "שמעון", "ורבנן", "דרבנן", "סברי", "משקה", "ואח\"כ", "מקריב", "את", "מנחתה", "ורבי", "שמעון", "סבר", "מקריב", "את", "מנחתה", "ואחר", "כך", "משקה", "שנאמר", "(במדבר", "ה,", "כו)", "ואחר", "ישקה"]
def context19ap15 : List String := ["ואם", "השקה", "ואחר", "כך", "הקריב", "את", "מנחתה", "כשרה"]
def words : List String := paragraph12 ++ paragraph13

def preferred (shimon offeringFirst : Bool) := shimon == offeringFirst
def accepted (shimon offeringFirst : Bool) :=
  preferred shimon offeringFirst || (shimon && !offeringFirst)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context19ap14.drop 13).take 3 = ["ורבי", "שמעון", "סבר"]) else
  false

theorem whyMentionItAgain (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context19ap14.drop 6).take 7 = ["דרבנן", "סברי", "משקה", "ואח\"כ", "מקריב", "את", "מנחתה"] ∧
     (words.drop 4).take 9 = ["היה", "משקה", "ואחר", "כך", "מקריב", "את", "מנחתה", "הא", "אקרבה"]) ∧
    (preferred s true ≠ preferred s false ∧ (preferred s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem descriptionAndPreference (first : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context19ap14.drop 6).take 7 = ["דרבנן", "סברי", "משקה", "ואח\"כ", "מקריב", "את", "מנחתה"] ∧
     (context19ap15.drop 0).take 8 = ["ואם", "השקה", "ואחר", "כך", "הקריב", "את", "מנחתה", "כשרה"] ∧
     (words.drop 15).take 7 = ["סדר", "מנחות", "כיצד", "הניף", "והגיש", "קמץ", "והקטיר"]) ∧
    (accepted true first = true ∧ (preferred true first ≠ accepted true first ↔ first = false)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.ProcedureVersusOrderOfTheOffering
