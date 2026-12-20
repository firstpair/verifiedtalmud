import VerifiedTalmud.Catalog
/-! 31a:4. Rabbi Yoḥanan can explain the result even without Rabbi Meir’s premise. Fix a failure to rise after there was an opportunity to do so. Hold the original fall excusable and assume no warning was given. Rav Naḥman bar Yitzḥak considers an opportunity to warn. Rabbi Yoḥanan invokes preoccupation if there was no time to rise. -/
namespace Talmud.TheSecondPotterFalls
open Catalog

def words : List String := ["מתני׳", "שני", "קדרין", "שהיו", "מהלכין", "זה", "אחר", "זה", "ונתקל", "הראשון", "ונפל", "ונתקל", "השני", "בראשון", "הראשון", "חייב", "בנזקי", "שני:"]
def context31ap5 : List String := ["גמ׳", "אמר", "רבי", "יוחנן", "לא", "תימא", "מתני'", "ר'", "מאיר", "היא", "דאמר", "נתקל", "פושע", "הוא", "וחייב", "אלא", "אפילו", "לרבנן", "דאמרי", "אנוס", "הוא", "ופטור", "הכא", "חייב", "שהיה", "לו", "לעמוד", "ולא", "עמד"]
def context31ap6 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "אפילו", "תימא", "לא", "היה", "לו", "לעמוד", "היה", "לו", "להזהיר", "ולא", "הזהיר"]
def context31ap7 : List String := ["ורבי", "יוחנן", "אמר", "כיון", "דלא", "היה", "לו", "לעמוד", "לא", "היה", "לו", "להזהיר", "דטריד"]


def firstPotter (faultAtFall couldRise warningRule couldWarn : Bool) :=
  faultAtFall || couldRise || (warningRule && couldWarn)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context31ap5.drop 1).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((context31ap5.drop 8).take 2 = ["מאיר", "היא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context31ap6.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem standing (fault warning : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 6 = ["ונתקל", "הראשון", "ונפל", "ונתקל", "השני", "בראשון"] ∧
     (words.drop 14).take 4 = ["הראשון", "חייב", "בנזקי", "שני:"]) ∧
    (firstPotter fault true false warning = true ∧ firstPotter false false false warning = false) := by
  refine ⟨by decide, ?_⟩
  cases fault <;> cases warning <;> decide

theorem warning (rise warn : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (context31ap7.drop 12).take 1 = ["דטריד"] ∧
     (words.drop 1).take 7 = ["שני", "קדרין", "שהיו", "מהלכין", "זה", "אחר", "זה"]) ∧
    ((firstPotter false rise true warn ≠ firstPotter false rise false warn ↔ rise = false ∧ warn = true)) := by
  refine ⟨by decide, ?_⟩
  cases rise <;> cases warn <;> decide

end Talmud.TheSecondPotterFalls
